import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0250
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0250
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34433,4,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10878787173485114,-9711376327869119),(-9020707891895283,-8610882487532389),(-12918559768513574,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1557720891785595)]),((768,34433,6,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-9677627433125516,-8610882487532389),(-12918559768513574,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,34437,3,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-9462910934987239,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1247952500775947)]),((768,34439,1,0),[(71921417145622478,72510936958291515),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10878787173485114,-10538825074313705),(-9149062643003164,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1524504502661931)]),((768,34451,0,0),[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,6189958033024885),(-10878787173485114,-10708806123899410),(-9136322860377257,-8610882487532389),(-12068654520585049,-11898673470999344),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]),((768,34452,0,0),[(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10878787173485114,-10538825074313705),(-8879972565267777,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9857847078694075),(-2719696793371279,-2039772595028460),(-2152720621883098,-2018175583015405)]),((768,34452,1,0),[(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10878787173485114,-10538825074313705),(-9069235078600125,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9832305543911391),(-2039772595028460,-1359848396685640),(-2152720621883098,-1670450674202291)]),((768,34455,1,0),[(72510936958291515,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-12068654520585049,-11898673470999344),(-10763603109415486,-9833044134250280),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]),((768,34455,4,0),[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9177320749081077,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1554910645618116)]),((768,34455,5,0),[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9177320749081077,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1549638191462361)]),((768,34456,2,0),[(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-9230721190870705,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9919036225823262),(-2719696793371279,-2039772595028460),(-2152720621883098,-1478319187763321)]),((768,34456,3,0),[(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-9242506930951548,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9889590610595603),(-2039772595028460,-1359848396685640),(-2152720621883098,-1460939616657314)]),((768,34457,5,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-9636677823009702,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1095356133881827)]),((768,34457,7,0),[(70742377520284405,71921417145622478),(348406209287400683,350174768725407793),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-9665129764015578,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1077614833653748)]),((768,34457,9,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-9636677823009702,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,34473,1,0),[(71921417145622478,72510936958291515),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1221348116481203)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34433S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34433S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34433S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34433S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34433S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34433S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34437S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34437S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34437S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34439S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34439S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34439S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34451S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34451S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34451S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34452S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34452S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34452S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34452S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34452S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34452S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34455S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34455S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34455S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34455S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34455S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34455S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34455S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34455S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34455S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34456S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34456S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34456S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34456S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34456S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34456S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34457S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34457S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34457S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34457S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34457S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34457S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34457S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34457S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34457S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34473S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34473S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34473S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0250
