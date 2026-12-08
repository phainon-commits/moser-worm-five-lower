import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0025
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2362,3,0),[(2358079250676146,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8616038928961742,9687242798473936),(-13088540818099279,-12918559768513574),(12647233653563194,12781778692430888),(-5439393586742557,-4079545190056918),(2152720621883097,2941097714220484)]),((527,2370,0,0),[(0,4716158501352293),(311708600948753149,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12748578718927869,-12578597669342164),(12781778692430888,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3138034001029903)]),((527,2370,1,0),[(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12918559768513574,-12578597669342164),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3732421241578082)]),((527,2370,2,0),[(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10332336247370666),(-12918559768513574,-12578597669342164),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,2993906563163061)]),((527,2371,0,0),[(0,2358079250676146),(311708600948753149,312150740808254927),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12408616619756459,-12238635570170754),(12781778692430888,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3093635714463434)]),((527,2375,0,0),[(0,4716158501352293),(311708600948753149,312150740808254927),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-11898673470999344,-11558711371827934),(12109053498092420,12378143575827807),(-4079545190056918,-2719696793371279),(2930245840558372,4305441243766194)]),((527,2375,1,0),[(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10142600675933458),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((527,2375,4,0),[(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,4225922085865639)]),((527,2380,1,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10727652855174023),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,2380,2,0),[(2358079250676146,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10753916407048967),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,2380,8,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10475977296477752),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]),((527,2385,9,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-16318180760227671,-14958332363542032),(13975377969880041,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((527,2385,10,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12935124998734958,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((527,2385,11,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17760492047674298),(11839963420357033,12561485476946032),(-14876677238410207,-13598483966856393),(14375136207779897,15069044353181679),(-5439393586742557,-4079545190056918),(2312687039495416,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2362S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2362S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2362S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2370S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2370S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2370S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2370S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2370S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2370S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2370S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2370S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2370S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2371S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2371S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2371S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2375S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2375S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2375S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2375S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2375S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2375S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2375S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2375S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2375S3O0.localLedger at h
  simp at h
theorem linksP527L2375S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2375S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2375S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2375S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2375S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2375S5O0.localLedger at h
  simp at h
theorem linksP527L2380S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2380S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2380S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2380S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2380S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2380S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2380S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2380S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2380S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2385S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2385S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2385S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2385S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2385S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2385S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2385S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2385S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2385S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0025
