import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0004
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1515,6,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12468837425411766,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,8,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-11734205210163508,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,10,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-11734200166131925,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,12,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-12679778826198396,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,14,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-12679778826198396,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,15,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-9695806843525345,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,16,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9695806843525345,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,17,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-12248921971863652,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,18,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-12248921971863652,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1565,0,0),[(71921417145622478,72510936958291515),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(12270828921603062,13598483966856391),(-8879972565267777,-8610882487532389),(8159090380113834,9486244625088601),(-12916323731298583,-12647233653563196),(2719696793371278,4595042875932448),(-3945226051746533,-2152720621883098)]),((625,1582,0,0),[(69563337894946331,70742377520284405),(310382181370247816,311266461089251372),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8879972565267777,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4017047296876017,-2152720621883098)]),((625,1589,5,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4654713769555255),(0,2719696793371278),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]),((625,1589,6,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-5447863956921715),(0,2719696793371278),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]),((625,1592,0,0),[(61310060517579817,66026219018932111),(310824321229749594,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8275905467824512,-6458161865649292),(8159090380113834,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1615,2,0),[(60131020892241743,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-3787698063116458,-2152720621883098)]),((625,1615,4,0),[(60131020892241743,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4225241862177921,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1515S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1515S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1515S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1515S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1515S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1515S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S15O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1515S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S16O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1515S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S17O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1515S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S18O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1565S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1565S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1565S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1582S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1582S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1582S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1589S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1589S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1589S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1589S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1589S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1589S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1592S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1592S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1592S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1615S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1615S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1615S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L1615S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1615S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1615S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0004
