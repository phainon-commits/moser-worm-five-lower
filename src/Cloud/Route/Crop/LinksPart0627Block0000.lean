import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0627Block0000
import Cloud.Route.Crop.Target0627
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0627Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((627,190,1,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4449134174340987),(0,2719696793371278),(0,2152720621883097)]),((627,259,1,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4584686037941376),(2719696793371278,5439393586742556),(0,2152720621883097)]),((627,372,0,0),[(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12912367769385901,-8610882487532389),(0,2719696793371278),(0,538180155470774)]),((627,392,0,0),[(69563337894946331,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12063076789928552,-8610882487532389),(2719696793371278,5439393586742556),(0,538180155470774)]),((627,392,1,0),[(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12779404935139295,-8610882487532389),(0,5439393586742556),(0,1076360310941548)]),((627,474,1,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4505966719334641),(5439393586742556,6799241983428195),(0,2152720621883097)]),((627,477,0,0),[(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8680747368983742),(5439393586742556,6799241983428195),(0,538180155470774)]),((627,477,2,0),[(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-5536061731448199,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6759618413186664),(5439393586742556,6799241983428195),(0,2152720621883097)]),((627,477,3,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6468727670663073,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-5717996347754860),(5439393586742556,6799241983428195),(0,2152720621883097)]),((627,477,4,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-7539844350486482,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4527869345618410),(5439393586742556,6799241983428195),(0,2152720621883097)]),((627,490,0,0),[(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8780729442439188),(5439393586742556,6799241983428195),(0,538180155470774)]),((627,490,4,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7349466025310455,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-5527285116494378),(5439393586742556,6799241983428195),(0,2152720621883097)]),((627,490,5,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8428026975173922,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]),((627,769,0,0),[(73100456770960552,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8073038841025772,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(0,1076360310941548)]),((627,769,3,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-6936285619369155,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(0,2152720621883097)]),((627,769,4,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-6983316169845830,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-5376062887918562),(8159090380113834,9518938776799473),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0627.rows batchQueries = true := by native_decide
theorem linksP627L190S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L190S1O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L190S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP627L259S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L259S1O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L259S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP627L372S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L372S0O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L372S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP627L392S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L392S0O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L392S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP627L392S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L392S1O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L392S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP627L474S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L474S1O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L474S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP627L477S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L477S0O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L477S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP627L477S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L477S2O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L477S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP627L477S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L477S3O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L477S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP627L477S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L477S4O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L477S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP627L490S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L490S0O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L490S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP627L490S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L490S4O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L490S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP627L490S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L490S5O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L490S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP627L769S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L769S0O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L769S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP627L769S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L769S3O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L769S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP627L769S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L769S4O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L769S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0627Block0000
