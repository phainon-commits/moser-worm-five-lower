import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0577
def c17559 : Cut := ⟨17559,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(-3141556896802417,0),(-2719696793371279,0),(195630603205451,4305441243766194)]⟩
def f17559 : AnnotatedLeaf := [⟨⟨37720302994201736,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18597963203808824,[0, 6, 2, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11428400707401885,[0, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2808195624525652,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨1502731507989837,[2, 1, 8, 4, 10, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t17559 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))
def c17583 : Cut := ⟨17583,[(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f17583 : AnnotatedLeaf := [⟨⟨8025297514441506,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6751905656551221,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30818413346770646,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18414150334255969,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8047827185908592,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17583 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c17585 : Cut := ⟨17585,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8618191289295655),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f17585 : AnnotatedLeaf := [⟨⟨18940903831577895,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25033108890149194,[4, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨564493427650097,[4, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13919372011466968,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13599715877083779,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17585 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (1,1) .done .done) .done))
def c17656 : Cut := ⟨17656,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f17656 : AnnotatedLeaf := [⟨⟨17835815669997811,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12569632537270374,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨17344026409249648,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9403787256137341,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14904332165272760,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17656 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c17811 : Cut := ⟨17811,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17811 : AnnotatedLeaf := [⟨⟨4115962269421354,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9252239678120656,[0, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2395137572379028,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28303909991967186,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27990344526039709,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t17811 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done))
def c17845 : Cut := ⟨17845,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,21222713256085320),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12279150132562563),(-10878787173485114,0),(-3688267950831342,0)]⟩
def f17845 : AnnotatedLeaf := [⟨⟨7264359946649402,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨799140118186909,[2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨32437954217483276,[9, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22754129120378383,[2, 6, 1, 11, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8802010635229963,[4, 0, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t17845 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (2,3) .done .done) .done))
def c17933 : Cut := ⟨17933,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17933 : AnnotatedLeaf := [⟨⟨10368518959410494,[4, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23389605569356157,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9204203203631212,[5, 6, 10, 1, 4, 8]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11284354766673900,[8, 5, 6, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17810911538856171,[4, 0, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t17933 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,1) .done .done) .done) .done)
def c17984 : Cut := ⟨17984,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17984 : AnnotatedLeaf := [⟨⟨8801473526726015,[0, 9, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10134370185484851,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30410749598171295,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9427945347768304,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13283055379777469,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t17984 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def cuts : List Cut := [c17559,c17583,c17585,c17656,c17811,c17845,c17933,c17984]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17559,t17559,c17559.box),(f17583,t17583,c17583.box),(f17585,t17585,c17585.box),(f17656,t17656,c17656.box),(f17811,t17811,c17811.box),(f17845,t17845,c17845.box),(f17933,t17933,c17933.box),(f17984,t17984,c17984.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17559 : FifthStrict.CornerKernel.rawCheck f17559 t17559 c17559.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17559 : StrictCut c17559 := physical c17559 f17559 t17559 check17559
theorem check17583 : FifthStrict.CornerKernel.rawCheck f17583 t17583 c17583.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17583 : StrictCut c17583 := physical c17583 f17583 t17583 check17583
theorem check17585 : FifthStrict.CornerKernel.rawCheck f17585 t17585 c17585.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17585 : StrictCut c17585 := physical c17585 f17585 t17585 check17585
theorem check17656 : FifthStrict.CornerKernel.rawCheck f17656 t17656 c17656.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17656 : StrictCut c17656 := physical c17656 f17656 t17656 check17656
theorem check17811 : FifthStrict.CornerKernel.rawCheck f17811 t17811 c17811.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17811 : StrictCut c17811 := physical c17811 f17811 t17811 check17811
theorem check17845 : FifthStrict.CornerKernel.rawCheck f17845 t17845 c17845.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17845 : StrictCut c17845 := physical c17845 f17845 t17845 check17845
theorem check17933 : FifthStrict.CornerKernel.rawCheck f17933 t17933 c17933.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17933 : StrictCut c17933 := physical c17933 f17933 t17933 check17933
theorem check17984 : FifthStrict.CornerKernel.rawCheck f17984 t17984 c17984.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17984 : StrictCut c17984 := physical c17984 f17984 t17984 check17984
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17559
  · exact area17583
  · exact area17585
  · exact area17656
  · exact area17811
  · exact area17845
  · exact area17933
  · exact area17984
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0577
