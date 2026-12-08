import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0894Block0001
import Cloud.Route.Crop.Target0894
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0894Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((894,1697,4,0),[(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,2719696793371278),(8610882487532388,12096127446585928),(1359848396685639,2719696793371278),(0,2152720621883097)]),((894,1792,1,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12831156699177335),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]),((894,1834,0,0),[(11790396253380733,14148475504056880),(381124558890532219,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(6775906311742997,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]),((894,1857,2,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,11443092530250279),(0,1359848396685639),(1076360310941548,2152720621883097)]),((894,1857,3,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,11419430257520104),(0,1359848396685639),(1076360310941548,2152720621883097)]),((894,1912,0,0),[(9432317002704587,11790396253380733),(382008838609535774,385545957485549994),(8842797190035550,9727076909039105),(17678029156913308,19037877553598947),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(10763603109415485,11624875825609462),(1359848396685639,2039772595028458),(1076360310941548,2152720621883097)]),((894,2032,1,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(10763603109415485,11959131548801019),(0,1359848396685639),(2152720621883097,3229080932824645)]),((894,2180,0,0),[(9432317002704587,11790396253380733),(385545957485549994,389083076361564214),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12629540992211093),(0,1359848396685639),(3229080932824645,3767261088295419)]),((894,2195,0,0),[(9432317002704587,11790396253380733),(385545957485549994,389083076361564214),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12171480234399210),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419)]),((894,2195,1,0),[(9432317002704587,11790396253380733),(382008838609535774,385545957485549994),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12708476483599941),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419)]),((894,2527,0,0),[(9432317002704587,10611356628042660),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(16700502501522227,17678029156913308),(6631606656226404,7213002633145487),(10299872139528757,10878787173485113),(10763603109415485,10806996913121067),(2719696793371278,3399620991714097),(2152720621883097,3229080932824645)]),((894,2532,1,0),[(9432317002704587,11790396253380733),(382008838609535774,385545957485549994),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12123445201061647),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419)]),((894,2545,1,0),[(9432317002704587,11790396253380733),(382008838609535774,385545957485549994),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12059311780640070),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0894.rows batchQueries = true := by native_decide
theorem linksP894L1697S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L1697S4O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L1697S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP894L1792S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L1792S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L1792S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP894L1834S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L1834S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L1834S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP894L1857S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L1857S2O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L1857S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP894L1857S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L1857S3O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L1857S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP894L1912S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L1912S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L1912S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP894L2032S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2032S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2032S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP894L2115S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2115S7O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2115S7O0.localLedger at h
  simp at h
theorem linksP894L2180S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2180S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2180S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP894L2195S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2195S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2195S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP894L2195S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2195S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2195S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP894L2527S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2527S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2527S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP894L2532S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2532S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2532S0O0.localLedger at h
  simp at h
theorem linksP894L2532S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2532S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2532S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP894L2545S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2545S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2545S0O0.localLedger at h
  simp at h
theorem linksP894L2545S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2545S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2545S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0894Block0001
