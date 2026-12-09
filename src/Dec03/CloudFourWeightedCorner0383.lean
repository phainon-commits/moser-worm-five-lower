import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0383
def c16851 : Cut := ⟨16851,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f16851 : AnnotatedLeaf := [⟨⟨11812304845273820,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨29375195676223809,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6373104943904837,[6, 2, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨8538960298252617,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨15958028274272849,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16851 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def c16963 : Cut := ⟨16963,[(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16963 : AnnotatedLeaf := [⟨⟨26554676372302625,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9234000387860182,[9, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨5103829946161616,[9, 2, 1, 3, 7, 12]⟩,.terminal⟩,⟨⟨10699503267832730,[9, 5, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20465584063770781,[0, 8, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t16963 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c17520 : Cut := ⟨17520,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(1768559438007110,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,11558711371827932),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-3229080932824647,-1076360310941549)]⟩
def f17520 : AnnotatedLeaf := [⟨⟨2781114074843189,[0, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17856802426425542,[0, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16794590768188529,[0, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10591354979302559,[0, 9, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24033731789168115,[0, 9, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17520 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
def c17538 : Cut := ⟨17538,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17538 : AnnotatedLeaf := [⟨⟨3565501266141102,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1790897248479697,[0, 6, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1443772615453718,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12126865919165814,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨53130556988687603,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17538 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c17540 : Cut := ⟨17540,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17540 : AnnotatedLeaf := [⟨⟨5480850410262803,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4782653036575913,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5441200214740275,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14482504905200171,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41870385471148772,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t17540 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c17552 : Cut := ⟨17552,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17552 : AnnotatedLeaf := [⟨⟨11146414326799928,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4555391739105805,[0, 6, 7, 12, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨827596166447189,[0, 7, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8402913165866533,[0, 7, 1, 3, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨47125278639708479,[0, 7, 1, 5, 10]⟩,.terminal⟩]
def t17552 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c17556 : Cut := ⟨17556,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3578643130141740,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17556 : AnnotatedLeaf := [⟨⟨37720302994201736,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18597963203808824,[0, 6, 2, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11428400707401885,[0, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2808195624525652,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨1502731507989837,[2, 1, 8, 4, 10, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t17556 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c17557 : Cut := ⟨17557,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3578620792287588,0),(-2719696793371279,0),(70498988278887,4305441243766194)]⟩
def f17557 : AnnotatedLeaf := [⟨⟨37720302994201736,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18597963203808824,[0, 6, 2, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11428400707401885,[0, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2808195624525652,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨1502731507989837,[2, 1, 8, 4, 10, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t17557 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def cuts : List Cut := [c16851,c16963,c17520,c17538,c17540,c17552,c17556,c17557]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16851,t16851,c16851.box),(f16963,t16963,c16963.box),(f17520,t17520,c17520.box),(f17538,t17538,c17538.box),(f17540,t17540,c17540.box),(f17552,t17552,c17552.box),(f17556,t17556,c17556.box),(f17557,t17557,c17557.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16851 : FifthStrict.CornerKernel.rawCheck f16851 t16851 c16851.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16851 : StrictCut c16851 := physical c16851 f16851 t16851 check16851
theorem check16963 : FifthStrict.CornerKernel.rawCheck f16963 t16963 c16963.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16963 : StrictCut c16963 := physical c16963 f16963 t16963 check16963
theorem check17520 : FifthStrict.CornerKernel.rawCheck f17520 t17520 c17520.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17520 : StrictCut c17520 := physical c17520 f17520 t17520 check17520
theorem check17538 : FifthStrict.CornerKernel.rawCheck f17538 t17538 c17538.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17538 : StrictCut c17538 := physical c17538 f17538 t17538 check17538
theorem check17540 : FifthStrict.CornerKernel.rawCheck f17540 t17540 c17540.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17540 : StrictCut c17540 := physical c17540 f17540 t17540 check17540
theorem check17552 : FifthStrict.CornerKernel.rawCheck f17552 t17552 c17552.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17552 : StrictCut c17552 := physical c17552 f17552 t17552 check17552
theorem check17556 : FifthStrict.CornerKernel.rawCheck f17556 t17556 c17556.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17556 : StrictCut c17556 := physical c17556 f17556 t17556 check17556
theorem check17557 : FifthStrict.CornerKernel.rawCheck f17557 t17557 c17557.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17557 : StrictCut c17557 := physical c17557 f17557 t17557 check17557
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16851
  · exact area16963
  · exact area17520
  · exact area17538
  · exact area17540
  · exact area17552
  · exact area17556
  · exact area17557
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0383
