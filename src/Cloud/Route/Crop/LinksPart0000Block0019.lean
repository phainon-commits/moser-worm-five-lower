import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0019
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,8599,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-12378143575827809),(-19037877553598949,-16318180760227671),(-15755516875454689,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21757574346970227,-19037877553598949),(-13811534853708483,-12916323731298583),(-2719696793371279,0),(-3563784133675179,-2152720621883098)]),((0,8599,2,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11839963420357035,-11301783264886261),(-21757574346970227,-19037877553598949),(-14423300944786729,-12916323731298583),(-2719696793371279,0),(-3753186078451992,-2152720621883098)]),((0,8599,3,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-12378143575827809),(-21757574346970227,-19037877553598949),(-15646834568095103,-12916323731298583),(-2719696793371279,0),(-4152097639621901,-2152720621883098)]),((0,8599,4,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15919407549638314,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,5,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15294885823263473,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,6,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15441666421742792,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,7,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12645736657047058,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10038770726956385),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,8,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16131241023439134,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,9,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-20011716841759125,-16318180760227671),(-12916323731298583,-11194039867976988),(-13598483966856393,-10878787173485114),(-14943798166680596,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,10,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16162349727937188,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,12,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12376852303742649,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-9407968460685199),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,13,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12239509088354478,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9534794149647594),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,14,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21591396564751838,-16318180760227671),(-15919403226182671,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8599,15,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15441666421742792,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L8599S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L8599S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L8599S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L8599S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L8599S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L8599S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L8599S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L8599S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L8599S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L8599S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L8599S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L8599S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S11O0.localLedger at h
  simp at h
theorem linksP0L8599S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L8599S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S13O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L8599S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S14O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L8599S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8599S15O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8599S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0019
