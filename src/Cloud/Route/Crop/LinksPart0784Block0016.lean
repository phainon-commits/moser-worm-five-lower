import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0016
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,11380,1,0),[(70742377520284405,75458536021636699),(348406209287400683,348848349146902460),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9418152720738551,-9149062643003164),(-6799241983428197,-5439393586742557),(-10225422953944712,-9956332876209325),(0,2475529996261730),(-3938243670884258,-2152720621883098)]),((784,11380,2,0),[(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9418152720738551,-9149062643003164),(-6799241983428197,-5439393586742557),(-10225422953944712,-9956332876209325),(0,2719696793371278),(-4165650952484495,-2152720621883098)]),((784,11381,0,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9418152720738551,-9149062643003164),(-6799241983428197,-5439393586742557),(-10225422953944712,-9956332876209325),(0,2719696793371278),(-4112082616500759,-2152720621883098)]),((784,11381,1,0),[(70742377520284405,73100456770960552),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9418152720738551,-9149062643003164),(-6799241983428197,-5439393586742557),(-10225422953944712,-9956332876209325),(0,2719696793371278),(-4192383599296626,-2152720621883098)]),((784,11381,2,0),[(70742377520284405,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2764120660383631),(-9687242798473938,-9149062643003164),(-8159090380113836,-6799241983428197),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,11392,0,0),[(72510936958291515,73100456770960552),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4244234082238498,-2152720621883098)]),((784,11393,1,0),[(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-1359848396685640,-226920892840481),(-9066681357467421,-8610882487532389),(-6748051007615757,-5439393586742557),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-3028370989815460)]),((784,11396,0,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-10763603109415486,-10494513031680099),(0,2719696793371278),(-4305441243766195,-2180869200418073)]),((784,11415,0,0),[(71921417145622478,73100456770960552),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9418152720738551,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9956332876209325),(2719696793371278,4643294802628066),(-3640903053118331,-2152720621883098)]),((784,11422,0,0),[(73100456770960552,75458536021636699),(348406209287400683,348848349146902460),(12379916066049770,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2325368455470151)]),((784,11422,1,0),[(73100456770960552,75458536021636699),(348406209287400683,348848349146902460),(12379916066049770,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2399957432786631)]),((784,11423,1,0),[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4074929000438863,-2152720621883098)]),((784,11423,4,0),[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3525394729875533,-2152720621883098)]),((784,11423,5,0),[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4033133434169044,-2152720621883098)]),((784,11431,4,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-5295136445206447,-2719696793371279),(-10225422953944712,-9687242798473938),(2719696793371278,5295937725652148),(-4047559364495437,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L11380S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11380S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11380S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L11380S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11380S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11380S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L11380S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11380S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11380S7O0.localLedger at h
  simp at h
theorem linksP784L11381S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11381S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11381S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L11381S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11381S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11381S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L11381S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11381S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11381S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L11392S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11392S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11392S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L11393S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11393S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11393S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L11396S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11396S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11396S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L11415S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11415S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11415S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L11422S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11422S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11422S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L11422S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11422S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11422S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L11423S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11423S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11423S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L11423S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11423S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11423S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L11423S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11423S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11423S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L11431S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11431S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11431S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0016
