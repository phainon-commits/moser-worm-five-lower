import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0002Block0000
import Cloud.Route.Crop.Target0002
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0002Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((2,198,0,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-21757574346970227,-16318180760227671),(-12221635922729310,-8610882487532389),(-5439393586742557,0),(0,2685095097002236)]),((2,198,1,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4259144239596826)]),((2,198,2,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12641992544460847,-8610882487532389),(-5439393586742557,0),(0,3990782303849192)]),((2,210,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-21757574346970227,-16318180760227671),(-12409512408240340,-9266259275674269),(-5439393586742557,0),(0,2685095097002236)]),((2,210,1,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9268612676695548),(-5439393586742557,0),(0,4243529358968807)]),((2,210,2,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-9140827901156508),(-16318180760227671,-12860417126388315),(-12649125525694662,-10908122540593894),(-5439393586742557,0),(0,2182009872131694)]),((2,312,0,0),[(64847179393594037,66026219018932111),(21222713256085320,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-7755034267017588,-6458161865649292),(-19037877553598949,-16318180760227671),(-11347659452706447,-8610882487532389),(-7479166181771017,-6799241983428197),(0,1877941957386386)]),((2,312,1,0),[(64847179393594037,66026219018932111),(21222713256085320,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-7745093921920056,-6458161865649292),(-21757574346970227,-19037877553598949),(-11412161808009499,-8610882487532389),(-7479166181771017,-6799241983428197),(0,1820829828927865)]),((2,312,2,0),[(61310060517579817,66026219018932111),(7074237752028440,14148475504056880),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-7454874035596957,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-6706388747894906),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((2,312,3,0),[(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-7373451116061920,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-6735060464562598),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((2,314,0,0),[(64847179393594037,66026219018932111),(24759832132099540,28296951008113761),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-7534522176590841,-6458161865649292),(-21757574346970227,-19037877553598949),(-10763603109415486,-9536493267715008),(-7479166181771017,-6799241983428197),(0,1059992428455834)]),((2,314,1,0),[(64847179393594037,66026219018932111),(21222713256085320,24759832132099540),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-7355043283088991,-6470598285804297),(-21121457112562803,-19037877553598949),(-10406081430260962,-9475340149382840),(-7479166181771017,-6799241983428197),(0,771169018305190)]),((2,314,2,0),[(63668139768255964,66026219018932111),(21222713256085320,28296951008113761),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-8024326466304252,-6458161865649292),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((2,376,0,0),[(70742377520284405,73100456770960552),(21222713256085320,28296951008113761),(0,3537118876014220),(-27196967933712784,-25837119537027145),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-10450314704937085,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]),((2,376,1,0),[(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(0,3537118876014220),(-27196967933712784,-25837119537027145),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-10770489653677691,-8610882487532389),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((2,377,1,0),[(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(0,3537118876014220),(-25837119537027145,-24477271140341506),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-11155700183917229,-8610882487532389),(-10878787173485114,-8159090380113836),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0002.rows batchQueries = true := by native_decide
theorem linksP2L198S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L198S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L198S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP2L198S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L198S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L198S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP2L198S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L198S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L198S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP2L210S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L210S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L210S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP2L210S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L210S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L210S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP2L210S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L210S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L210S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP2L312S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L312S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L312S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP2L312S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L312S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L312S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP2L312S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L312S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L312S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP2L312S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L312S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L312S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP2L314S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L314S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L314S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP2L314S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L314S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L314S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP2L314S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L314S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L314S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP2L376S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L376S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L376S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP2L376S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L376S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L376S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP2L377S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L377S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L377S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0002Block0000
