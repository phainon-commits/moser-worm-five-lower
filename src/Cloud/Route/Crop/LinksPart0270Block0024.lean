import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0024
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8133,9,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(70235257484708,2152720621883097)]),((270,8133,10,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(717372259748353,2152720621883097)]),((270,8137,27,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10650394864574378),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8018203732538849)]),((270,8137,37,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20357448457377163,-19037877553598949),(9687242798473936,10057719712460540),(-13598483966856393,-11438245936475287),(10121098689872539,10763603109415485),(-2719696793371279,-507834540893581),(4305441243766194,5583785475979519)]),((270,8138,8,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10599760713819867),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8321030094938883)]),((270,8155,4,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(218900882624059,2152720621883097)]),((270,8159,6,0),[(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(65818126970183,2152720621883097)]),((270,8166,9,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12323781885733715),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]),((270,8166,13,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12323781885733715),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]),((270,8166,15,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11751114245180448),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((270,8166,17,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11255527333545493),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((270,8166,18,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11751114245180448),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((270,8169,0,0),[(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-17678029156913310,-16318180760227671),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(970767833214309,2152720621883097)]),((270,8187,0,0),[(0,589519812669036),(121588461362988816,122030601222490594),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(8879972565267775,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2324776142047159,3229080932824645)]),((270,8187,1,0),[(0,589519812669036),(121588461362988816,122030601222490594),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(8610882487532388,8879972565267775),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2312918344372278,3229080932824645)]),((270,8188,0,0),[(0,589519812669036),(121588461362988816,122030601222490594),(1768559438007110,3537118876014220),(-19037877553598949,-17678029156913310),(8879972565267775,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(3235617277179826,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8133S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8133S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8133S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8133S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8133S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8133S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8137S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8137S27O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8137S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8137S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8137S37O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8137S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8138S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8138S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8138S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8155S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8155S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8155S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8159S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8159S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8159S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8166S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8166S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8166S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8166S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8166S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8166S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8166S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8166S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8166S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8166S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8166S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8166S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8166S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8166S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8166S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8169S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8169S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8169S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8187S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8187S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8187S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8187S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8187S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8187S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8188S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8188S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8188S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0024
