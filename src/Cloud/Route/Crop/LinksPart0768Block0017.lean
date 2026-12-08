import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0017
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,14826,10,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12895780111238370,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,13,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12662713426202394,-10763603109415486),(-21477451170723723,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,19,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17117923496872660,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,20,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16963685657986356,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,23,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9498078643757449),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,24,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9414621538342721),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,25,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-18014150631358494,-16318180760227671),(-12893687558707508,-11568090838627872),(-16123898354606669,-14141277609785444),(-13759886852605857,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-1189031006131133)]),((768,14826,26,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15780335672569172,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,28,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12579177778010164,-10763603109415486),(-20383500159925635,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]),((768,14826,30,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12895229591219920,-10763603109415486),(-21655352002916142,-16318180760227671),(-12916323731298583,-9408506010336722),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,32,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-21274088787678002,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L14826S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L14826S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S11O0.localLedger at h
  simp at h
theorem linksP768L14826S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S12O0.localLedger at h
  simp at h
theorem linksP768L14826S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L14826S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S14O0.localLedger at h
  simp at h
theorem linksP768L14826S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L14826S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L14826S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L14826S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L14826S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L14826S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L14826S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S28O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L14826S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S29O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S29O0.localLedger at h
  simp at h
theorem linksP768L14826S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L14826S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S31O0.localLedger at h
  simp at h
theorem linksP768L14826S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S32O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0017
