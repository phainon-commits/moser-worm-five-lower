import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0285
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0285
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,35536,4,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-612282023451558)]),((768,35536,6,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-8159090380113836,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-775779263171735)]),((768,35536,7,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-775665412173156)]),((768,35538,0,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-8341792409797002,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-400477372688353)]),((768,35538,1,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8341792409797002),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-282049996311078)]),((768,35538,2,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-8341792409797002),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-461431612060977)]),((768,35538,6,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-304528362771210)]),((768,35540,0,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(6189958033024885,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1142233201683201)]),((768,35540,1,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,6189958033024885),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-630378567618243)]),((768,35540,3,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,6189958033024885),(-8159090380113836,-7356981632368610),(-8366068252940409,-8072702332061615),(-10628729307774994,-9518938776799475),(-10225422953944712,-9687242798473938),(-5330792704464234,-4079545190056918),(-2152720621883098,-1461106069699541)]),((768,35540,4,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-328638833736300)]),((768,35542,0,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8072702332061615,-7803612254326228),(-10878787173485114,-8159090380113836),(-9956332876209325,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-171910684400046)]),((768,35542,1,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7803612254326228),(-10878787173485114,-8159090380113836),(-9956332876209325,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-194203862843500)]),((768,35543,8,0),[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-370313343248136)]),((768,35543,12,0),[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-297552467092398)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L35536S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35536S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35536S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L35536S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35536S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35536S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L35536S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35536S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35536S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L35538S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35538S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35538S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L35538S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35538S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35538S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L35538S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35538S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35538S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L35538S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35538S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35538S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L35540S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35540S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35540S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L35540S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35540S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35540S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L35540S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35540S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35540S2O0.localLedger at h
  simp at h
theorem linksP768L35540S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35540S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35540S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L35540S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35540S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35540S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L35542S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35542S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35542S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L35542S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35542S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35542S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L35543S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35543S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35543S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L35543S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35543S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35543S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0285
