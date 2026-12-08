import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0251
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0251
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34481,1,0),[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9693679703349344),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]),((768,34495,0,0),[(72510936958291515,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10198862975142295,-10028881925556590),(-9687242798473938,-9149062643003164),(-11728692421413639,-11558711371827934),(-10763603109415486,-9768698143926291),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]),((768,34495,3,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9058448056772648,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9946463507841919),(-2719696793371279,-2039772595028460),(-2152720621883098,-1671080457574182)]),((768,34495,4,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9069052052311269,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9920388026287414),(-2039772595028460,-1359848396685640),(-2152720621883098,-1656834671232884)]),((768,34501,3,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-9189488394410321,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1498307243773502)]),((768,34504,3,0),[(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-9681669864151044,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]),((768,34508,1,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-9632587113396169,-8610882487532389),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,34519,3,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9325069081048325,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1344442663224315)]),((768,34520,4,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9470894195830701,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1262689719908584)]),((768,34520,5,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9470894195830701,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1254416066961149)]),((768,34520,8,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9470893475254761,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1244811510251833)]),((768,34547,1,0),[(72510936958291515,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-9178976677628066,-8839014578456656),(-9687242798473938,-9149062643003164),(-11048768223070819,-10878787173485114),(-10763603109415486,-9727545331395290),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,34547,4,0),[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9178976677628066,-8839014578456656),(-9207281576106107,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1537495045715089)]),((768,34547,5,0),[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9178976677628066,-8839014578456656),(-9207281576106107,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1532043168150179)]),((768,34548,2,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9491354949657771,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9694287148867084),(-2719696793371279,-2039772595028460),(-2152720621883098,-1217210569431545)]),((768,34548,3,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9494424603163786,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1205617943702724)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34481S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34481S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34481S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34495S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34495S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34495S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34495S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34495S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34495S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34495S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34495S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34495S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34501S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34501S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34501S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34504S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34504S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34504S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34508S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34508S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34508S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34519S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34519S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34519S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34520S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34520S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34520S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34520S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34520S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34520S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34520S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34520S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34520S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34547S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34547S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34547S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34547S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34547S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34547S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34547S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34547S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34547S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34548S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34548S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34548S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34548S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34548S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34548S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0251
