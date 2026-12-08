import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0016
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,864,0,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-3086223149764751),(-1359848396685640,0),(-2152720621883098,0)]),((577,864,1,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-3086223149764751),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,864,2,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2718418131365075),(-2719696793371279,0),(-2152720621883098,0)]),((577,864,3,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2718418131365075),(-2719696793371279,0),(-2152720621883098,0)]),((577,865,0,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-4305441243766195,-2692005420270472),(-2719696793371279,0),(-2152720621883098,0)]),((577,865,1,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-3229080932824647,-2959990855089260),(-2719696793371279,-1359848396685640),(-4305441243766195,-2772736586902746),(-2719696793371279,0),(-2152720621883098,0)]),((577,866,0,0),[(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2421810699618486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2654348121626251),(-2719696793371279,0),(-2152720621883098,0)]),((577,866,1,0),[(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2421810699618486),(-5439393586742557,-2719696793371279),(-4305441243766195,-3171171126800124),(-2719696793371279,0),(-2152720621883098,0)]),((577,1020,13,0),[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-6139387716536783,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]),((577,1023,7,0),[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-6249890919297707,-4305441243766195),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,1023,8,0),[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-6188618905935376,-4305441243766195),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,1023,11,0),[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-6105169006280052,-4305441243766195),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L864S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L864S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L864S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L864S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L864S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L864S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L864S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L864S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L864S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L864S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L864S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L864S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L865S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L865S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L865S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L865S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L865S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L865S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L866S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L866S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L866S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L866S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L866S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L866S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L1020S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L1020S13O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L1020S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L1023S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L1023S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L1023S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L1023S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L1023S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L1023S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L1023S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L1023S11O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L1023S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0016
