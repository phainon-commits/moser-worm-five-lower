import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0017
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,5649,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6344530642731181,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((513,5649,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6730972637252827,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((513,5649,2,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-7114856587186127,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((513,5649,3,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-7489439342881011,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((513,5649,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4959290410914472,-4305441243766195),(-10878787173485114,-5881739303870707),(-4305441243766195,-2673316562680795),(-2719696793371279,0),(-1923562340747739,0)]),((513,5672,0,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4036351166030808,-3767261088295421),(-10878787173485114,-8159090380113836),(-4305441243766195,-2659221376711036),(-2719696793371279,0),(-1947605798150374,0)]),((513,5672,1,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,-4036351166030808),(-10878787173485114,-8159090380113836),(-4305441243766195,-2863690564401180),(-2719696793371279,0),(-1712811172009369,0)]),((513,5769,2,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-1708048165043461),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,5769,3,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2014764916945603),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,5772,0,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-5381801554707744,-4305441243766195),(-12238635570170754,-10878787173485114),(-6451846017531867,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,5772,1,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-6458161865649292,-5381801554707744),(-12238635570170754,-10878787173485114),(-6458161865649292,-4309130592580936),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,5772,3,0),[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-6443254590594725,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2559689663218327),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,5778,2,0),[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2238223442392561),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,5790,0,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2558841545336501),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]),((513,5936,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6344530642731181,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((513,5936,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6730972637252827,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L5649S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5649S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5649S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L5649S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5649S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5649S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L5649S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5649S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5649S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L5649S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5649S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5649S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L5649S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5649S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5649S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L5672S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5672S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5672S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L5672S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5672S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5672S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L5769S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5769S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5769S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L5769S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5769S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5769S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L5772S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5772S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5772S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L5772S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5772S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5772S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L5772S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5772S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5772S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L5778S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5778S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5778S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L5790S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5790S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5790S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L5936S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5936S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5936S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L5936S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5936S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5936S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0017
