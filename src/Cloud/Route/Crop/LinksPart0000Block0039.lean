import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0039
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0039
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11738,2,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14952282227802622,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11738,3,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14584032614047731,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11738,4,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14949026665703988,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,11738,5,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14226235674883983,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11738,6,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14052491845291612,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11738,7,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14542554821767619,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-73154310619185)]),((0,11738,8,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14952282227802622,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11738,9,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14916655512158389,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11738,10,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14472641661728260,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-142582523050669)]),((0,11738,11,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9390644373926600),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11752,0,0),[(73100456770960552,75458536021636699),(33602629322135091,34486909041138646),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-7534522176590841,-7265432098855454),(-13598483966856393,-12238635570170754),(-10763603109415486,-9780390209134885),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11807,0,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-19377839652770359,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-14268114827962886,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((0,11807,1,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-14373042934673096,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((0,11807,2,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-14323879479412898,-12916323731298583),(-2719696793371279,0),(-7221324564680927,-4305441243766195)]),((0,11807,3,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-14716773510904700,-12916323731298583),(-2719696793371279,0),(-7909481072926602,-4305441243766195)]),((0,11807,4,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-14323879479412898,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11738S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11738S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11738S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11738S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11738S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11738S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11738S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11738S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11738S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11738S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11752S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11752S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11752S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11807S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11807S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11807S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L11807S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L11807S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0039
