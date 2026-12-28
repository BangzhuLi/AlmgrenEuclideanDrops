import CrossingQuestion
import Lean.Replay


open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets : List Name := []
  let objects : List Name := [`CrossingQuestion.Family, `CrossingQuestion.pathEdge, `CrossingQuestion.ContainsPath, `CrossingQuestion.ex, `CrossingQuestion.HasConstant, `CrossingQuestion.ProjectionConjecture]
  let modName := fun (n : Name) => match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => `PaperIV4
  let own := fun (n : Name) => [`Crossing,`Frontier,`LiMath,`OAI,`PaperIV4,`PaperIV5,`PaperIV51,`OrderedProjection,`CrossingQuestion].any (fun k => k.isPrefixOf (modName n))
  let mut deps : Std.HashMap Name ConstantInfo := {}
  let mut counts := 0
  let mut axs : NameSet := {}
  let mut todo := targets ++ objects
  let out ← IO.FS.Handle.mk "question-graph.tsv" .write
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if deps.contains n then continue
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial {n}"
    if let .axiomInfo _ := ci then
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throwError "Axiom outside whitelist {n}"
      axs := axs.insert n
    deps := deps.insert n ci
    let mut next := ci.getUsedConstantsAsSet.toList
    match ci with
    | .inductInfo v => next := v.ctors ++ v.all ++ next
    | .ctorInfo v => next := v.induct :: next
    | .recInfo v => next := v.all ++ next
    | .quotInfo _ => next := [`Eq,`Quot,`Quot.mk,`Quot.lift,`Quot.ind] ++ next
    | _ => pure ()
    if own n then
      counts := counts + 1
      let kind := match ci with
        | .thmInfo _ => "thm"
        | .defnInfo _ => "def"
        | _ => "other"
      let xs := String.intercalate " " ((next.filter own).map (fun u => toString u))
      out.putStrLn s!"{n}\t{modName n}\t{kind}\t{xs}"
    for u in next do
      unless deps.contains u do todo := u :: todo
  out.flush
  IO.println s!"CLOSURE {deps.size} constants, {counts} local, axioms {axs.toList}"
  let fresh ← mkEmptyEnvironment
  let checked ← fresh.toKernelEnv.replay deps
  for n in targets do
    let some (.thmInfo ci) := checked.find? n | throwError "Not a theorem {n}"
    let some (.thmInfo orig) := env.find? n | throwError "Missing original {n}"
    unless ci.type == orig.type && ci.value == orig.value do throwError "Changed {n}"
    IO.println s!"REPLAYED {n}"
  for n in objects do
    let some ci := checked.find? n | throwError "Missing object {n}"
    let some orig := env.find? n | throwError "Missing object in source {n}"
    unless ci.type == orig.type && ci.value? == orig.value? do throwError "Changed object {n}"
    IO.println s!"CHECKED {n}"
  IO.println s!"KERNEL PASS {targets.length} proofs, {objects.length} objects. {deps.size} constants, {counts} local, axioms {axs.toList}"
