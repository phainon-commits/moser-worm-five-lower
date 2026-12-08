import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0241
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0241
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,31062,11,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-7213770767097931,-6458161865649292),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,-168218453281542)]),((768,31177,7,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5455214552089524),(-4079545190056918,-2719696793371279),(-4305441243766195,-1356955464429001)]),((768,31609,0,0),[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-12385448774711374,-10763603109415486),(-8159090380113836,-7479166181771017),(-12254061840046378,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,32001,6,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(-11346156331294816,-10878787173485114),(-8853720182319908,-8610882487532389),(-5439393586742557,-5007989094693124),(-9842953494582377,-9558933443650300),(-2719696793371279,-1359848396685640),(-2152720621883098,-1885828661053836)]),((768,32001,7,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(-11773271955347111,-10878787173485114),(-9071519304331128,-8610882487532389),(-5439393586742557,-4759469388399738),(-9899965462985185,-9340034722754061),(-1359848396685640,-26223920198223),(-2152720621883098,-1692042011679816)]),((768,32002,6,0),[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9530560045421927,-8610882487532389),(-5439393586742557,-4759469388399738),(-10107058988250190,-9037591706754309),(-2719696793371279,-1359848396685640),(-2152720621883098,-1364486924157845)]),((768,32002,7,0),[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9703830456621468,-8610882487532389),(-5439393586742557,-4759469388399738),(-10109434006549680,-8877517202750933),(-1359848396685640,0),(-2152720621883098,-1229525212252627)]),((768,32274,0,0),[(71921417145622478,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10002077558920393,-8610882487532389),(-13598483966856393,-12918559768513574),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,32345,0,0),[(73100456770960552,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10111600778402401,-8610882487532389),(-13598483966856393,-10878787173485114),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,32345,1,0),[(73100456770960552,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10536776612023194,-8610882487532389),(-13598483966856393,-10878787173485114),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,32345,2,0),[(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12104079002088013,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((768,32345,3,0),[(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12104051620202279,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((768,32354,3,0),[(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-12003322309496658),(-9149062643003164,-8610882487532389),(-12494993611471593,-10878787173485114),(-12916323731298583,-12287045483141298),(-2719696793371279,0),(-2152720621883098,-708504852226045)]),((768,32361,0,0),[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-13598483966856393,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]),((768,32361,6,0),[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-14572490428634736,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L31062S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L31062S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L31062S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L31177S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L31177S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L31177S6O0.localLedger at h
  simp at h
theorem linksP768L31177S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L31177S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L31177S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L31609S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L31609S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L31609S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L32001S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32001S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32001S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L32001S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32001S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32001S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L32002S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32002S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32002S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L32002S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32002S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32002S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L32274S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32274S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32274S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L32345S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32345S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32345S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L32345S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32345S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32345S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L32345S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32345S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32345S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L32345S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32345S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32345S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L32354S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32354S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32354S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L32361S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32361S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32361S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L32361S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32361S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32361S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0241
