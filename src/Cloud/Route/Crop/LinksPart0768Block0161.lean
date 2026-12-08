import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0161
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0161
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27775,46,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-683382692640662)]),((768,27779,14,0),[(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-12238635570170754,-10878787173485114),(-12610665505452858,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27779,15,0),[(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-13598483966856393,-12238635570170754),(-12532426810998357,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2704515339171397)]),((768,27781,13,0),[(66026219018932111,70742377520284405),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2316553649991491)]),((768,27781,15,0),[(66026219018932111,70742377520284405),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2307748212000056)]),((768,27783,10,0),[(66026219018932111,70742377520284405),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-12238635570170754,-10878787173485114),(-12840514818915041,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27783,12,0),[(66026219018932111,70742377520284405),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-13598483966856393,-12238635570170754),(-12759011194874681,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2546396478270210)]),((768,27783,13,0),[(66026219018932111,70742377520284405),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-13598483966856393,-12238635570170754),(-12868033614078125,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2491119656731835)]),((768,27783,14,0),[(66026219018932111,70742377520284405),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-12238635570170754,-10878787173485114),(-12249741266707863,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3025210543740957)]),((768,27784,6,0),[(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-12238635570170754,-10878787173485114),(-12879488609802335,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,27784,15,0),[(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-12238635570170754,-10878787173485114),(-12879488609802335,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,27784,17,0),[(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-12238635570170754,-10878787173485114),(-12491090972178499,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2779738423315411)]),((768,27789,5,0),[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-21258860856329966,-19037877553598949),(-11839963420357035,-10763603109415486),(-13598483966856393,-11025598756729868),(-12160492171884367,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-983220826615944)]),((768,27797,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-250779882802379)]),((768,27797,2,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-815893725772650)]),((768,27797,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-844537339978667)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27775S46O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27775S46O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27775S46O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27779S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27779S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27779S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27779S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27779S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27779S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27781S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27781S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27781S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27781S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27781S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27781S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27783S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27783S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27783S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27783S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27783S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27783S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27783S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27783S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27783S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27783S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27783S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27783S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27784S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27784S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27784S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27784S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27784S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27784S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27784S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27784S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27784S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27789S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27789S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27789S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27797S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27797S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27797S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27797S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27797S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27797S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27797S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27797S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27797S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0161
