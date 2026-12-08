import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0894Block0004
import Cloud.Route.Crop.Target0894
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0894Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((894,3461,13,0),[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12540848182013569),(16318180760227669,21757574346970226),(12916323731298582,16552391719856969),(5439393586742556,8159090380113834),(0,4305441243766194)]),((894,3462,0,0),[(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(10611356628042660,12379916066049770),(19037877553598947,21757574346970226),(8610882487532388,11964435708298151),(13598483966856391,16318180760227669),(12916323731298582,15569872734206954),(5439393586742556,6799241983428195),(185688816956038,4305441243766194)]),((894,3462,1,0),[(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(10611356628042660,12379916066049770),(19037877553598947,21757574346970226),(8610882487532388,11623862695837289),(10878787173485113,13598483966856391),(12916323731298582,15045013145570031),(5439393586742556,6799241983428195),(0,4305441243766194)]),((894,3462,2,0),[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,11593835575825744),(16318180760227669,21757574346970226),(12916323731298582,16091201500736019),(5439393586742556,8159090380113834),(1322229468710243,4305441243766194)]),((894,4184,0,0),[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(14148475504056880,15917034942063990),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14131551275742205),(0,2719696793371278),(2152720621883097,4305441243766194)]),((894,4579,1,0),[(0,2358079250676146),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,14704714672542453),(13338446484659989,16020041744319803),(0,3955440936277350),(2152720621883097,3229080932824645)]),((894,4842,0,0),[(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(17685594380071100,19454153818078210),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,16119894114105981),(0,1359848396685639),(4305441243766194,6458161865649291)]),((894,4842,1,0),[(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,15010667613947793),(0,2719696793371278),(4305441243766194,6458161865649291)]),((894,5017,0,0),[(0,4716158501352293),(367860363105478894,374934600857507334),(17685594380071100,18569874099074655),(16318180760227669,19037877553598947),(8610882487532388,10830053902061323),(16318180760227669,19037877553598947),(12916323731298582,16707376075417506),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388)]),((894,5017,1,0),[(0,4716158501352293),(374934600857507334,382008838609535774),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,11276092570883918),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]),((894,5017,2,0),[(0,4716158501352293),(382008838609535774,389083076361564214),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,12375152465099294),(10878787173485113,16318180760227669),(12916323731298582,16727788550656570),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]),((894,5017,3,0),[(0,4716158501352293),(382008838609535774,389083076361564214),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,11683751923970032),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0894.rows batchQueries = true := by native_decide
theorem linksP894L3461S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S13O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP894L3462S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3462S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3462S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP894L3462S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3462S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3462S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP894L3462S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3462S2O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3462S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP894L4184S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L4184S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L4184S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP894L4579S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L4579S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L4579S0O0.localLedger at h
  simp at h
theorem linksP894L4579S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L4579S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L4579S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP894L4579S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L4579S2O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L4579S2O0.localLedger at h
  simp at h
theorem linksP894L4842S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L4842S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L4842S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP894L4842S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L4842S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L4842S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP894L5017S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L5017S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L5017S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP894L5017S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L5017S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L5017S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP894L5017S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L5017S2O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L5017S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP894L5017S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L5017S3O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L5017S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0894Block0004
