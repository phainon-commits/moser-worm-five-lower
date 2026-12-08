import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0048
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0048
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,10088,18,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(9687242798473936,10603131568068961),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(677496307783704,2152720621883097)]),((270,10088,19,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(9687242798473936,10607465832350342),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1059250235237242,2152720621883097)]),((270,10088,21,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(416905783553060,2152720621883097)]),((270,10088,32,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4095245639077857)]),((270,10089,4,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(199273114584068,2152720621883097)]),((270,10089,5,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(161509170700671,2152720621883097)]),((270,10099,0,0),[(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-10878787173485114,-10793796648692262),(9687242798473936,10669551375949361),(-12323626094963607,-12238635570170754),(11839963420357033,12109053498092420),(-4759469388399738,-4079545190056918),(3229080932824645,4305441243766194)]),((270,10100,0,0),[(0,589519812669036),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-10538825074313705,-10198862975142295),(9687242798473936,10610149257152315),(-12408616619756459,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((270,10100,1,0),[(0,589519812669036),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-10538825074313705,-10198862975142295),(9687242798473936,10642836022959799),(-12408616619756459,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((270,10125,0,0),[(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-10198862975142295,-9858900875970885),(8617326598167200,9687242798473936),(-11898673470999344,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((270,10126,4,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(9687242798473936,10746905923725017),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((270,10126,5,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(9687242798473936,10293757332098700),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((270,10126,6,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(9687242798473936,10746905923725017),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((270,10126,7,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(9687242798473936,10361608924372634),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4188516268224611)]),((270,10149,4,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2239114074254870,4305441243766194)]),((270,10155,0,0),[(0,589519812669036),(120262041784483484,122030601222490594),(5305678314021330,7074237752028440),(-8839014578456656,-8499052479285246),(9687242798473936,10656555068288681),(-11048768223070819,-10878787173485114),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L10088S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10088S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10088S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L10088S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10088S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10088S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L10088S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10088S21O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10088S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L10088S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10088S32O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10088S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L10089S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10089S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10089S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L10089S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10089S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10089S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L10099S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10099S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10099S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L10100S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10100S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10100S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L10100S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10100S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10100S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L10125S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10125S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10125S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L10126S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10126S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10126S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L10126S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10126S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10126S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L10126S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10126S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10126S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L10126S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10126S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10126S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L10149S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10149S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10149S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L10155S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10155S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10155S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0048
