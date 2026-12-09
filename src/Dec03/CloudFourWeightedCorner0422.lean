import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0422
def c25488 : Cut := ⟨25488,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3721413381703116,3762589149724788),(-13770788456212374,-13647261152147355),(-7534522176590841,-7334798065236749),(-14073110761309414,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25488 : AnnotatedLeaf := [⟨⟨14614466009388927,[6, 2, 7, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨72045992837333,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11513361378087170,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7565849511395054,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14002478917057779,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24289392229161669,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t25488 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c26070 : Cut := ⟨26070,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,14148475504056880),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26070 : AnnotatedLeaf := [⟨⟨11119072011831056,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12987550645392441,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20016451458032980,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8324202070228432,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9571825988375566,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10038491864067458,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26070 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c26107 : Cut := ⟨26107,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26107 : AnnotatedLeaf := [⟨⟨8254498245754251,[0, 9, 2, 7, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18443295920105350,[0, 9, 2, 7, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30982573259108169,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨645555194604878,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4258118143715843,[0, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9473553274639441,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t26107 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done .done))
def c26112 : Cut := ⟨26112,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26112 : AnnotatedLeaf := [⟨⟨8051943980371167,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5341896923820666,[0, 9, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7607441075050303,[0, 6, 2, 7, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨34653328229244365,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3152612044937309,[0, 9, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13250371784504122,[0, 9, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26112 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c26638 : Cut := ⟨26638,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(4421398595017775,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-7479166181771017,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f26638 : AnnotatedLeaf := [⟨⟨2272997716699325,[2, 7, 10, 1, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨1533611429626821,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14690156228300623,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨23377418540534116,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14181230807490901,[2, 7, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16002179315276146,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t26638 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c26735 : Cut := ⟨26735,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-727773773447727),(-5439393586742557,0),(0,1076360310941548)]⟩
def f26735 : AnnotatedLeaf := [⟨⟨11342706069577091,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4566221639757127,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16760641697448687,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16588435937201056,[2, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4650972034869648,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18148616659074324,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t26735 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c26748 : Cut := ⟨26748,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f26748 : AnnotatedLeaf := [⟨⟨8178720365581800,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8545262501855283,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2575881864138014,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16533039106702529,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11223688735230050,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25001001464420256,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26748 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c26942 : Cut := ⟨26942,[(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-8159090380113836,0),(0,4305441243766194)]⟩
def f26942 : AnnotatedLeaf := [⟨⟨219984772953578,[0, 6, 2, 7, 1, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7025651375437398,[4, 0, 6, 2, 7, 12, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3765168247534182,[4, 0, 6, 2, 7, 1, 9]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6840544783841186,[2, 7, 1, 8, 4, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4781749866692242,[4, 0, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨49424494991469347,[4, 0, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t26942 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c25488,c26070,c26107,c26112,c26638,c26735,c26748,c26942]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25488,t25488,c25488.box),(f26070,t26070,c26070.box),(f26107,t26107,c26107.box),(f26112,t26112,c26112.box),(f26638,t26638,c26638.box),(f26735,t26735,c26735.box),(f26748,t26748,c26748.box),(f26942,t26942,c26942.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25488 : FifthStrict.CornerKernel.rawCheck f25488 t25488 c25488.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25488 : StrictCut c25488 := physical c25488 f25488 t25488 check25488
theorem check26070 : FifthStrict.CornerKernel.rawCheck f26070 t26070 c26070.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26070 : StrictCut c26070 := physical c26070 f26070 t26070 check26070
theorem check26107 : FifthStrict.CornerKernel.rawCheck f26107 t26107 c26107.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26107 : StrictCut c26107 := physical c26107 f26107 t26107 check26107
theorem check26112 : FifthStrict.CornerKernel.rawCheck f26112 t26112 c26112.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26112 : StrictCut c26112 := physical c26112 f26112 t26112 check26112
theorem check26638 : FifthStrict.CornerKernel.rawCheck f26638 t26638 c26638.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26638 : StrictCut c26638 := physical c26638 f26638 t26638 check26638
theorem check26735 : FifthStrict.CornerKernel.rawCheck f26735 t26735 c26735.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26735 : StrictCut c26735 := physical c26735 f26735 t26735 check26735
theorem check26748 : FifthStrict.CornerKernel.rawCheck f26748 t26748 c26748.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26748 : StrictCut c26748 := physical c26748 f26748 t26748 check26748
theorem check26942 : FifthStrict.CornerKernel.rawCheck f26942 t26942 c26942.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26942 : StrictCut c26942 := physical c26942 f26942 t26942 check26942
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25488
  · exact area26070
  · exact area26107
  · exact area26112
  · exact area26638
  · exact area26735
  · exact area26748
  · exact area26942
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0422
