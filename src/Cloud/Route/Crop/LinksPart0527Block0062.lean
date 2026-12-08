import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0062
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0062
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,5812,4,0),[(9432317002704587,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,16464438220574274),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,5812,5,0),[(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16223651284913074),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,5812,10,0),[(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17173454681717989),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,5812,13,0),[(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,16464438220574274),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,5923,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(408085213466878,2935722217705255),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,5923,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3229080932824645,3767261088295419),(-21757574346970227,-16464052712446170),(9765965719960,2459897101235202),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,5923,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4140125990948440),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,5937,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-21757574346970227,-16471433571803475),(0,1430036996878209),(-8159090380113836,-5439393586742557),(0,4248112942525560)]),((527,5937,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(1190248779470374,1614540466412322),(-21751589963785377,-17919957665008054),(0,919954259050644),(-8055728445210040,-5439393586742557),(0,3696259858586088)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L5812S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S3O0.localLedger at h
  simp at h
theorem linksP527L5812S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L5812S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L5812S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S6O0.localLedger at h
  simp at h
theorem linksP527L5812S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S7O0.localLedger at h
  simp at h
theorem linksP527L5812S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S8O0.localLedger at h
  simp at h
theorem linksP527L5812S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S9O0.localLedger at h
  simp at h
theorem linksP527L5812S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L5812S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S12O0.localLedger at h
  simp at h
theorem linksP527L5812S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L5812S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S14O0.localLedger at h
  simp at h
theorem linksP527L5923S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5923S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5923S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L5923S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5923S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5923S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L5923S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5923S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5923S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L5937S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5937S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5937S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L5937S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5937S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5937S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0062
