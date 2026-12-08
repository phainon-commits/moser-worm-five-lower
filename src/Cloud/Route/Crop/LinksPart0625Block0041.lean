import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0041
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0041
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5863,21,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7509793451468904,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5863,28,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7500441816914662,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5866,1,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7201647076901050,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-7265432098855454),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,5866,4,0),[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,17678029156913308),(-7469389317339957,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5866,11,0),[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,17678029156913308),(-7469389317339957,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5866,12,0),[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,17678029156913308),(-7469389317339957,-6458161865649292),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5877,10,0),[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-8094279258020332,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5877,12,0),[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(12238635570170752,13598483966856391),(-8242357613768274,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5877,13,0),[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8507763747008472,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5881,0,0),[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8577994681037538,-6458161865649292),(10878787173485113,11558711371827932),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,5881,2,0),[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8308933066051796,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6736910183001552),(0,2719696793371278),(-2152720621883098,0)]),((625,5887,0,0),[(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16488161809813373),(-6974780227256097,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-3019484126742764,-2152720621883098)]),((625,5900,0,0),[(65436699206263074,66026219018932111),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(16318180760227669,16998104958570488),(-8098551552770840,-7534522176590841),(10878787173485113,11048768223070817),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,5902,0,0),[(64847179393594037,66026219018932111),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(16318180760227669,16998104958570488),(-8358502926142367,-7534522176590841),(10878787173485113,11218749272656522),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,5902,4,0),[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8577630069611706,-7534522176590841),(10878787173485113,11558711371827932),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,5936,2,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(10878787173485113,11558711371827932),(-7377201713831594,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5863S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5863S21O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5863S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5863S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5863S28O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5863S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5866S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5866S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5866S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5866S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5866S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5866S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5866S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5866S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5866S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5866S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5866S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5866S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5877S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5877S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5877S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5877S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5877S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5877S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5877S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5877S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5877S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5881S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5881S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5881S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5881S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5881S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5881S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5887S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5887S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5887S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5900S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5900S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5900S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5902S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5902S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5902S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L5902S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5902S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5902S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L5936S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5936S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5936S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0041
