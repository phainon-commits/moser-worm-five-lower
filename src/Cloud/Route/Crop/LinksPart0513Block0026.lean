import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0026
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,6889,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6441986376939658,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6889,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3543703123368688),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6889,5,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2888554757799907),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6889,6,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2200609378304763),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6894,0,0),[(60720540704910780,61310060517579817),(330720614907329582,332489174345336692),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3524355659369505),(-2209753644614165,-2039772595028460),(-538180155470775,0)]),((513,6896,0,0),[(60720540704910780,61310060517579817),(327183496031315362,328952055469322472),(3094979016512442,3537118876014220),(-1359848396685640,-679924198342820),(-3030610539838160,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3444285981450500),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6900,0,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3094979016512442,3537118876014220),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2237322001891147),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6900,3,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2995376538081433),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6900,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2374602527172505),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6903,1,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,1768559438007110),(-5439393586742557,-2719696793371279),(-3901734970289002,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]),((513,6903,2,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,1768559438007110),(-5439393586742557,-2719696793371279),(-3765185109011188,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2221254599572570),(-1359848396685640,0),(-1076360310941549,0)]),((513,6903,3,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,1768559438007110),(-2719696793371279,0),(-4059368883582313,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]),((513,6903,6,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,1768559438007110),(-2719696793371279,0),(-3849697137602631,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2175819404227895),(-1359848396685640,0),(-1076360310941549,0)]),((513,6905,4,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3789726484388625,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]),((513,6905,10,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2155027906044191),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]),((513,6905,15,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3655386629519955,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2360767469117223),(-1359848396685640,-679924198342820),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L6889S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6889S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6889S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L6889S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6889S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6889S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L6889S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6889S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6889S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L6889S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6889S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6889S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L6894S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6894S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6894S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L6896S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6896S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6896S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L6900S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6900S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6900S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L6900S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6900S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6900S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L6900S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6900S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6900S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L6903S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6903S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6903S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L6903S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6903S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6903S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L6903S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6903S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6903S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L6903S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6903S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6903S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L6905S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6905S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6905S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L6905S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6905S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6905S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L6905S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6905S15O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6905S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0026
