import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0008
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,576,1,0),[(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(339962099171409,679924198342819),(-3229080932824647,-3094535893956954),(-5439393586742557,-4079545190056918),(-4305441243766195,-3560045785696490),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,576,2,0),[(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(0,339962099171409),(-3229080932824647,-3094535893956954),(-5439393586742557,-4079545190056918),(-4305441243766195,-3560045785696490),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,579,0,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3435233385911515),(-1359848396685640,-679924198342820),(-538180155470775,-403635116603082)]),((577,579,1,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3288647342936098),(-1359848396685640,-679924198342820),(-538180155470775,0)]),((577,579,2,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2585079156477591),(-1359848396685640,-679924198342820),(-538180155470775,0)]),((577,579,3,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2669181897934899),(-1359848396685640,-679924198342820),(-538180155470775,0)]),((577,579,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2753285359968147),(-1359848396685640,-679924198342820),(-538180155470775,0)]),((577,580,9,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2679952346515748),(-1359848396685640,-679924198342820),(-1076360310941549,0)]),((577,581,11,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2288384174754244),(-679924198342820,0),(-2152720621883098,0)]),((577,582,0,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2660893833468657),(-1359848396685640,0),(-1076360310941549,0)]),((577,582,1,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2666621691618731),(-1359848396685640,0),(-1076360310941549,0)]),((577,582,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(0,339962099171409),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2669203515213110),(-1359848396685640,0),(-1076360310941549,0)]),((577,583,0,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1699810495857048,2039772595028458),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]),((577,583,1,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3251621989391590),(-1359848396685640,0),(-1076360310941549,0)]),((577,583,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-2452816001469094),(-1359848396685640,0),(-2152720621883098,0)]),((577,584,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6444745462215370,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L576S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L576S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L576S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L576S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L576S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L576S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L579S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L579S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L579S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L579S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L579S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L579S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L579S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L579S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L579S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L579S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L579S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L579S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L579S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L579S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L579S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L580S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L580S9O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L580S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L581S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L581S11O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L581S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L582S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L582S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L582S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L582S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L582S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L582S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L582S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L582S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L582S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L583S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L583S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L583S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L583S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L583S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L583S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L583S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L583S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L583S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L584S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L584S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L584S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0008
