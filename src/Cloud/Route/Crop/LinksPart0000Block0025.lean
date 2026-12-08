import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0025
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,10013,8,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17180161802571039,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,9,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9878960674323128),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,10,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9684168100936338),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,11,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10602041336671166),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,12,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10406077106805319),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,13,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16403740506236425,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,14,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19017840858712792,-16318180760227671),(-12916323731298583,-11204398867695880),(-13598483966856393,-10878787173485114),(-14409706559095534,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-894961803134528)]),((0,10013,15,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21297802941875884,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15595278080136906,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,16,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8687682912409892),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,17,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-9409616417860846),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,18,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-20776961284682516,-16318180760227671),(-16878357937430403,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-14631294469401)]),((0,10013,21,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21030096009658055,-16318180760227671),(-12916323731298583,-10708695222758584),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,22,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21106252239644860,-16318180760227671),(-12916323731298583,-10726286643191063),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,25,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17197581005353768,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,27,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9687801244827730),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L10013S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L10013S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L10013S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L10013S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L10013S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L10013S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S13O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L10013S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S14O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L10013S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S15O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L10013S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S16O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L10013S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S17O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L10013S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S18O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L10013S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S20O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S20O0.localLedger at h
  simp at h
theorem linksP0L10013S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S21O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L10013S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S22O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L10013S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S25O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L10013S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S27O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0025
