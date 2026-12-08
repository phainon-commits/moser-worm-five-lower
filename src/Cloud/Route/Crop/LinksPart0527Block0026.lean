import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0026
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2385,13,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12683912770368352),(-16318180760227671,-14958332363542032),(14237384425833530,15069044353181679),(-5439393586742557,-4079545190056918),(2165241349423127,3229080932824645)]),((527,2385,15,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(13191407199418074,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((527,2385,25,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-13598483966856393,-12238635570170754),(13290870458196447,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((527,2423,0,0),[(4716158501352293,5895198126690366),(312150740808254927,313035020527258482),(0,3537118876014220),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2875538994588836,4305441243766194)]),((527,2423,2,0),[(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4242301497566401)]),((527,2423,3,0),[(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10024303723801391),(-12238635570170754,-11558711371827934),(12378143575827807,12840027709579344),(-4079545190056918,-2719696793371279),(2152720621883097,3076951499139892)]),((527,2427,1,0),[(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4230137455116858)]),((527,2427,2,0),[(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3572799259265264)]),((527,2427,3,0),[(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10570903809135498),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3474284278424430)]),((527,2428,0,0),[(4716158501352293,5895198126690366),(312150740808254927,313035020527258482),(0,3537118876014220),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2438593273557887,4305441243766194)]),((527,2428,4,0),[(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10051466554449929),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3186107945468247)]),((527,2439,5,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12882324796703667),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((527,2442,2,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(15069044353181679,16010793872700975),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((527,2445,1,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(16145404664123228,16798109556678184),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2445,2,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16798108115526303),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2445,3,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16798093704007495),(-4079545190056918,-2719696793371279),(2152720621883097,4068871839084035)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2385S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2385S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2385S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2385S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2385S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2385S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2385S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2385S25O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2385S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2423S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2423S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2423S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2423S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2423S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2423S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2423S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2423S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2423S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2427S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2427S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2427S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2427S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2427S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2427S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2427S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2427S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2427S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2428S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2428S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2428S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2428S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2428S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2428S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2439S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2439S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2439S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2442S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2442S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2442S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2445S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2445S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2445S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2445S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2445S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2445S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2445S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2445S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2445S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0026
