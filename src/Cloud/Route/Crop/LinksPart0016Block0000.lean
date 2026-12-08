import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0016Block0000
import Cloud.Route.Crop.Target0016
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0016Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((16,439,0,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-13992684042240132,-12916323731298583),(-10878787173485114,-5588368338960330),(-15887563137105132,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((16,439,1,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-14551790443595460,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((16,439,3,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-5439393586742557,-1532546130156564),(-14728476384752400,-12916323731298583),(-9313668849095585,-5439393586742557),(-15187079015671448,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((16,439,4,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-5439393586742557,0),(-15064561650256581,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((16,567,0,0),[(64847179393594037,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-14461133343384463,-12916323731298583),(-13598395696303696,-10878787173485114),(-15161758697702461,-12916323731298583),(0,679924198342819),(-4305441243766195,0)]),((16,567,1,0),[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-16251605307944148,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]),((16,574,0,0),[(64847179393594037,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-14950113294222080,-12916323731298583),(-10878787173485114,-7469941999086227),(-15084860995073005,-12916323731298583),(0,679924198342819),(-4305441243766195,0)]),((16,574,1,0),[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-16251605307944148,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]),((16,651,0,0),[(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-16261523315187528,-8610882487532389),(0,679924198342819),(-8610882487532389,-4305441243766195)]),((16,651,1,0),[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-14131033902217013,-8610882487532389),(-16318180760227671,-10878787173485114),(-16716326349172957,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]),((16,651,2,0),[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-14131037505096715,-8610882487532389),(-10878787173485114,-5439393586742557),(-17171273498346461,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]),((16,716,0,0),[(60131020892241743,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-16933726992689147,-12916323731298583),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(0,679924198342819),(-4305441243766195,-2152720621883098)]),((16,716,2,0),[(56593902016227524,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-12916323731298583,-8912539355181187),(-8159090380113836,-5439393586742557),(-16733615848286417,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]),((16,716,5,0),[(56593902016227524,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-5044662086602787),(-2719696793371279,0),(-12628456525420822,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]),((16,1113,0,0),[(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-16987113022959967,-12916323731298583),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]),((16,1113,2,0),[(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4617975205235018),(-21757574346970227,-16318180760227671),(-13620967017060136,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-540258296482828)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0016.rows batchQueries = true := by native_decide
theorem linksP16L439S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L439S0O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L439S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP16L439S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L439S1O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L439S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP16L439S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L439S3O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L439S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP16L439S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L439S4O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L439S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP16L567S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L567S0O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L567S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP16L567S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L567S1O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L567S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP16L574S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L574S0O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L574S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP16L574S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L574S1O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L574S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP16L651S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L651S0O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L651S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP16L651S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L651S1O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L651S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP16L651S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L651S2O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L651S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP16L716S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L716S0O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L716S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP16L716S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L716S2O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L716S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP16L716S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L716S5O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L716S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP16L1113S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L1113S0O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L1113S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP16L1113S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L1113S2O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L1113S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0016Block0000
