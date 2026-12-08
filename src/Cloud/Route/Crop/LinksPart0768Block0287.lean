import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0287
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0287
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,35685,3,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-8159090380113836,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3246110304023629)]),((768,35685,4,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-8159090380113836,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1391780899627532)]),((768,35710,1,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-100009455341180)]),((768,35710,2,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-67500671790969)]),((768,35710,4,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2789296863164542)]),((768,35710,5,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-920367869640421)]),((768,35711,1,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-179231015378359)]),((768,35711,2,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-146722231828148)]),((768,35711,4,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-531470152313962)]),((768,35756,1,0),[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-4079545190056918,-3075557184695257),(-8457187962905131,-8072702332061615),(-6799241983428197,-6119317785085377),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]),((768,35827,5,0),[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-284291708061598)]),((768,35827,8,0),[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-267594522371129)]),((768,35830,1,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-7997250104768560,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-328712332482219)]),((768,35832,0,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(0,3537118876014220),(-6799241983428197,-6542738025499428),(-7668686210930058,-7568802135802503),(-9975863006209394,-9518938776799475),(-9534138425541850,-9081342195550377),(-2719696793371279,-1359848396685640),(-2152720621883098,-1108628422127673)]),((768,35832,2,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-145577236658885)]),((768,35832,4,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-125989820871555)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L35685S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35685S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35685S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L35685S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35685S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35685S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L35710S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35710S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35710S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L35710S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35710S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35710S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L35710S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35710S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35710S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L35710S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35710S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35710S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L35711S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35711S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35711S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L35711S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35711S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35711S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L35711S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35711S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35711S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L35756S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35756S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35756S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L35827S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35827S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35827S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L35827S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35827S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35827S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L35830S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35830S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35830S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L35832S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35832S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35832S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L35832S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35832S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35832S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L35832S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35832S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35832S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0287
