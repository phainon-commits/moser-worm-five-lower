import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0023
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,10750,5,0),[(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14308915999434982),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10784,0,0),[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8072702332061613,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12760522242621656),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,10807,0,0),[(9432317002704587,10611356628042660),(155633230544625685,159170349420639905),(8842797190035550,9727076909039105),(14958332363542030,16318180760227669),(7534522176590839,8571742243602867),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(2719696793371278,3399620991714097),(2152720621883097,3229080932824645)]),((382,10807,1,0),[(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(8842797190035550,10611356628042660),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,13802781297184755),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]),((382,10839,0,0),[(9432317002704587,10611356628042660),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(7265432098855452,7534522176590839),(9518938776799473,10878787173485113),(11839963420357033,12461192114684342),(2719696793371278,3399620991714097),(2152720621883097,2287265660750790)]),((382,10839,1,0),[(9432317002704587,10611356628042660),(155633230544625685,157401789982632795),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(7265432098855452,7534522176590839),(9518938776799473,10878787173485113),(11839963420357033,12621012975956704),(2719696793371278,3399620991714097),(2152720621883097,2287265660750790)]),((382,10857,4,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(5063624763049808,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,14829923389094637),(2719696793371278,4079545190056917),(0,2152720621883097)]),((382,10857,5,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6614784090322310,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,14397411371824842),(2719696793371278,4079545190056917),(0,2152720621883097)]),((382,10910,0,0),[(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(12916323731298582,15882563060654840),(0,2719696793371278),(0,4305441243766194)]),((382,11418,6,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8545573087176113),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]),((382,11790,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10497667352859109),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(6799241983428195,8159090380113834),(1614540466412322,2152720621883097)]),((382,12466,0,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(11839963420357033,12219679559051180),(13598483966856391,15751114156458972),(10763603109415485,12853181823370968),(5439393586742556,6119317785085375),(2152720621883097,4305441243766194)]),((382,12593,0,0),[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12211513271918862),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L10750S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10750S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10750S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L10784S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10784S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10784S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L10807S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10807S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10807S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L10807S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10807S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10807S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L10807S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10807S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10807S2O0.localLedger at h
  simp at h
theorem linksP382L10831S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10831S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10831S0O0.localLedger at h
  simp at h
theorem linksP382L10831S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10831S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10831S1O0.localLedger at h
  simp at h
theorem linksP382L10839S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10839S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10839S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L10839S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10839S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10839S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L10857S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10857S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10857S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L10857S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10857S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10857S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L10910S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10910S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10910S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L11418S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L11418S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L11418S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L11790S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L11790S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L11790S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L12466S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12466S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12466S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L12593S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12593S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12593S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0023
