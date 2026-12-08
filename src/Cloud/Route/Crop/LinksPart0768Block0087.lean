import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0087
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0087
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27199,6,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4067882488317894,-2152720621883098)]),((768,27199,10,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2576395495820080)]),((768,27199,11,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2202624108634064)]),((768,27199,12,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-769071421742745)]),((768,27199,13,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-636873839144822)]),((768,27199,15,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-702808699417347)]),((768,27199,16,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-768553327641612)]),((768,27200,2,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-328826183480799)]),((768,27200,3,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-363766190253850)]),((768,27200,6,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3853591850560381,-2152720621883098)]),((768,27200,8,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8587396755907607,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27200,10,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8383809553168488,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2967521233954192)]),((768,27200,11,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2571988453368721)]),((768,27200,12,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8399854617632913,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-984594964934247)]),((768,27200,14,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8325234655550996,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1055897395386657)]),((768,27200,15,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8250614693469080,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1128811754217696)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27199S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27199S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27199S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27199S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27199S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27199S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27199S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27199S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27199S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27199S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27199S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27199S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27199S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27199S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27199S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27199S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27199S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27199S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27199S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27199S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27199S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27200S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27200S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27200S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27200S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27200S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27200S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27200S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27200S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27200S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27200S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27200S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27200S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27200S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27200S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27200S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27200S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27200S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27200S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27200S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27200S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27200S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27200S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27200S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27200S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27200S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27200S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27200S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0087
