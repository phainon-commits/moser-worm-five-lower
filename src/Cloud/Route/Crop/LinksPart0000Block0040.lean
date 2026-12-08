import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0040
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0040
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11807,5,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-14273137962843270,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11807,6,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-14716773510904700,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11807,7,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-14671285713516378,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11807,8,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-13972144745635561,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11807,9,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-14716772790328760,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11807,10,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-14606389923749879,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,11807,11,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-14323879479412898,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11807,13,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-14668303970275088,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11807,14,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-14003550327421051,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-38644487682540)]),((0,11807,15,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-14323879479412898,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11807,17,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-14716773510904700,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11807,18,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-13681279223269882,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-140569233873249)]),((0,11807,19,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-12916323731298583,-10309877336460924),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11807,20,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-9097041383563420),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11807S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11807S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11807S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11807S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11807S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11807S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11807S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11807S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S12O0.localLedger at h
  simp at h
theorem linksP0L11807S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S13O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11807S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S14O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11807S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S15O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11807S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S16O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S16O0.localLedger at h
  simp at h
theorem linksP0L11807S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S17O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11807S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S18O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11807S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S19O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11807S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S20O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0040
