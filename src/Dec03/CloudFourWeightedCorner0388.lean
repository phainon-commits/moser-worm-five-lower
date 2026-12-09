import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0388
def c20505 : Cut := ⟨20505,[(56593902016227524,61310060517579817),(317456419122276257,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,4079545190056917),(-2152720621883098,0)]⟩
def f20505 : AnnotatedLeaf := [⟨⟨15818919255765831,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19980960478914954,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9149465003458805,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13418060673109020,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13690188626679324,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t20505 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c20541 : Cut := ⟨20541,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f20541 : AnnotatedLeaf := [⟨⟨12113901677134480,[0, 2, 7, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6537340695533205,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19067958140345269,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7843866652774763,[0, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26494526872140217,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20541 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c20592 : Cut := ⟨20592,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f20592 : AnnotatedLeaf := [⟨⟨23226535487053436,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21244416695432280,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18783971668252015,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨857905176594207,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7944765010595995,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t20592 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c20705 : Cut := ⟨20705,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(1768559438007110,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f20705 : AnnotatedLeaf := [⟨⟨17846951360687023,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23374218823070862,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨11181815945666800,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8404849001533275,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11249758906969974,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20705 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c20725 : Cut := ⟨20725,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20725 : AnnotatedLeaf := [⟨⟨212591303517316,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27739584459075690,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20909025632789061,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10439911317740264,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12756481324805602,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20725 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c20911 : Cut := ⟨20911,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-14981494376425)]⟩
def f20911 : AnnotatedLeaf := [⟨⟨10595848192040540,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23627432283369252,[0, 9, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18496612954318767,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8722589475736720,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10615111132462654,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20911 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c20921 : Cut := ⟨20921,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20921 : AnnotatedLeaf := [⟨⟨15679207234850176,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5168070444167934,[2, 7, 3, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨22990604296481671,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5470522971770099,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22749189090658054,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t20921 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c20963 : Cut := ⟨20963,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f20963 : AnnotatedLeaf := [⟨⟨9759282676103014,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨11013840841894164,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨5181767012709242,[0, 9, 6, 2, 7, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨39912947526262464,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6189755980959050,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20963 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def cuts : List Cut := [c20505,c20541,c20592,c20705,c20725,c20911,c20921,c20963]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20505,t20505,c20505.box),(f20541,t20541,c20541.box),(f20592,t20592,c20592.box),(f20705,t20705,c20705.box),(f20725,t20725,c20725.box),(f20911,t20911,c20911.box),(f20921,t20921,c20921.box),(f20963,t20963,c20963.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20505 : FifthStrict.CornerKernel.rawCheck f20505 t20505 c20505.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20505 : StrictCut c20505 := physical c20505 f20505 t20505 check20505
theorem check20541 : FifthStrict.CornerKernel.rawCheck f20541 t20541 c20541.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20541 : StrictCut c20541 := physical c20541 f20541 t20541 check20541
theorem check20592 : FifthStrict.CornerKernel.rawCheck f20592 t20592 c20592.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20592 : StrictCut c20592 := physical c20592 f20592 t20592 check20592
theorem check20705 : FifthStrict.CornerKernel.rawCheck f20705 t20705 c20705.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20705 : StrictCut c20705 := physical c20705 f20705 t20705 check20705
theorem check20725 : FifthStrict.CornerKernel.rawCheck f20725 t20725 c20725.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20725 : StrictCut c20725 := physical c20725 f20725 t20725 check20725
theorem check20911 : FifthStrict.CornerKernel.rawCheck f20911 t20911 c20911.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20911 : StrictCut c20911 := physical c20911 f20911 t20911 check20911
theorem check20921 : FifthStrict.CornerKernel.rawCheck f20921 t20921 c20921.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20921 : StrictCut c20921 := physical c20921 f20921 t20921 check20921
theorem check20963 : FifthStrict.CornerKernel.rawCheck f20963 t20963 c20963.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20963 : StrictCut c20963 := physical c20963 f20963 t20963 check20963
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20505
  · exact area20541
  · exact area20592
  · exact area20705
  · exact area20725
  · exact area20911
  · exact area20921
  · exact area20963
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0388
