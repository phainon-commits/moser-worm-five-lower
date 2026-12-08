import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0019
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,6474,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-8610882487532389,-5848576237366632),(-2719696793371279,0),(-2152720621883098,0)]),((513,6474,2,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-6344617111844026),(-2719696793371279,0),(-2152720621883098,0)]),((513,6503,0,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-6940738778680699,-6458161865649292),(-4079545190056918,-2719696793371279),(-6458161865649292,-5082332355613935),(-1699810495857050,-1359848396685640),(-2152720621883098,-1076360310941549)]),((513,6509,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6088481188076807),(-2719696793371279,0),(-2152720621883098,0)]),((513,6509,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-1613557600829645),(-2719696793371279,0),(-2152720621883098,0)]),((513,6509,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-970199298797350),(-2719696793371279,0),(-2152720621883098,0)]),((513,6509,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8295720585609002,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((513,6509,12,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-970198578221409),(-2719696793371279,0),(-2152720621883098,0)]),((513,6509,13,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-970200739949230),(-2719696793371279,0),(-2152720621883098,0)]),((513,6509,17,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,-1164527821278536),(-2719696793371279,0),(-2152720621883098,0)]),((513,6509,18,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,-640715950058924),(-2719696793371279,0),(-2152720621883098,0)]),((513,6558,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2420342526139961),(-2719696793371279,0),(-2152720621883098,0)]),((513,6558,4,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-885577742662969),(-2719696793371279,0),(-2152720621883098,0)]),((513,6558,5,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-885578463238909),(-2719696793371279,0),(-2152720621883098,0)]),((513,6558,8,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-1015947224100149),(-2719696793371279,0),(-2152720621883098,0)]),((513,6558,9,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-337004720404104),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L6474S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6474S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6474S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L6474S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6474S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6474S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L6503S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6503S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6503S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L6509S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6509S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6509S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L6509S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6509S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6509S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L6509S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6509S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6509S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L6509S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6509S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6509S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L6509S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6509S12O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6509S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L6509S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6509S13O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6509S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L6509S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6509S17O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6509S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L6509S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6509S18O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6509S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L6558S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6558S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6558S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L6558S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6558S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6558S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L6558S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6558S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6558S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L6558S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6558S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6558S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L6558S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6558S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6558S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0019
