import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0268Block0001
import Cloud.Route.Crop.Target0268
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0268Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((268,992,6,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(5357425191220652,8610882487532388),(-5439393586742557,0),(-3778578454015017,0)]),((268,992,7,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(5357424470644711,8610882487532388),(-5439393586742557,0),(-3778579174590958,0)]),((268,992,8,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-3767974458476396,0)]),((268,992,9,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-3778904154340069,0)]),((268,1904,0,0),[(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,6256191635320384),(-19377839652770359,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((268,1937,0,0),[(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,6727251943384678),(-19037877553598949,-17678029156913310),(4705452403821122,6458161865649291),(-8159090380113836,-6799241983428197),(-1345450388676937,-1076360310941549)]),((268,1937,1,0),[(14148475504056880,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19402398547150345),(6458161865649291,6993722727576787),(-19037877553598949,-17678029156913310),(5444415280471059,6458161865649291),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]),((268,2009,0,0),[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(992772781281611,4305441243766194),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((268,2009,1,0),[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(1132742495972465,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((268,2009,5,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(0,3183975761260665),(-16318180760227671,-13598483966856393),(474144733377088,4305441243766194),(-10878787173485114,-8159090380113836),(-6749312736087361,-4305441243766195)]),((268,2009,6,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(0,3106510965366131),(-16318180760227671,-13598483966856393),(226325697113727,4305441243766194),(-8159090380113836,-5439393586742557),(-6765298713324675,-4305441243766195)]),((268,2013,0,0),[(14148475504056880,15327515129394953),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(1274577061197021,4305441243766194),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((268,2013,1,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2591143523591823,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6792877316290811),(-8159090380113836,-5439393586742557),(-3159779541758669,0)]),((268,2013,2,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(711035514928657,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0268.rows batchQueries = true := by native_decide
theorem linksP268L992S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S6O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP268L992S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S7O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP268L992S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S8O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP268L992S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S9O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP268L999S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L999S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L999S0O0.localLedger at h
  simp at h
theorem linksP268L999S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L999S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L999S1O0.localLedger at h
  simp at h
theorem linksP268L1904S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L1904S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L1904S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP268L1937S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L1937S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L1937S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP268L1937S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L1937S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L1937S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP268L2009S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2009S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2009S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP268L2009S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2009S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2009S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP268L2009S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2009S5O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2009S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP268L2009S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2009S6O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2009S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP268L2013S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2013S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2013S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP268L2013S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2013S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2013S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP268L2013S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2013S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2013S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0268Block0001
