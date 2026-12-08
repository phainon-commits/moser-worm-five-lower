import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0001
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,344,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-4305441243766195,-3586423188570014),(-1699810495857050,-1359848396685640),(-538180155470775,0)]),((577,344,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(0,679924198342819),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-4305441243766195,-3631617711550603),(-1699810495857050,-1359848396685640),(-538180155470775,0)]),((577,344,3,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-4305441243766195,-3253623028778023),(-1699810495857050,-1359848396685640),(-538180155470775,0)]),((577,344,4,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(0,679924198342819),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-4305441243766195,-3298817551758611),(-1699810495857050,-1359848396685640),(-538180155470775,0)]),((577,346,0,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(0,679924198342819),(-3640589602584266,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3575984925497680),(-1699810495857050,-1359848396685640),(-538180155470775,-403635116603082)]),((577,346,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3538394640415914),(-1699810495857050,-1359848396685640),(-538180155470775,0)]),((577,347,1,0),[(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3450449067468564),(-2039772595028460,-1359848396685640),(-538180155470775,-403635116603082)]),((577,347,2,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2550420174321288),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((577,347,3,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-3229080932824647,-2633628681036585),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((577,350,7,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3367386117093224,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]),((577,350,8,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3935581142784557,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]),((577,350,9,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3856066308339644,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]),((577,354,1,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-3713627179901109),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((577,354,2,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-2922167463690779),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((577,354,4,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-2994171014533179),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((577,354,6,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-2313594244604353),(-2039772595028460,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L344S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L344S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L344S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L344S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L344S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L344S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L344S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L344S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L344S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L344S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L344S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L344S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L346S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L346S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L346S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L346S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L346S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L346S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L347S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L347S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L347S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L347S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L347S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L347S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L347S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L347S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L347S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L350S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L350S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L350S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L350S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L350S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L350S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L350S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L350S9O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L350S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L354S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L354S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L354S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L354S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L354S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L354S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L354S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L354S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L354S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L354S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L354S6O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L354S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0001
