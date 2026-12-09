import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0865
def c13295 : Cut := ⟨13295,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f13295 : AnnotatedLeaf := [⟨⟨9209581366277421,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15075360489529480,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨25348826186974316,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8741457837515735,[2, 10, 1, 6, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨13682368157630982,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t13295 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (2,3) .done .done)))) .done)
def c13345 : Cut := ⟨13345,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13345 : AnnotatedLeaf := [⟨⟨27409617432356465,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨3085795845146310,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17585917232321565,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨13989772613220850,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9986490914882744,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t13345 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done))))
def c13460 : Cut := ⟨13460,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f13460 : AnnotatedLeaf := [⟨⟨14340215930447396,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14522875085679451,[4, 9, 6, 2, 7, 1, 8]⟩,(.rotate 6 .terminal)⟩,⟨⟨8030534580288054,[4, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22987075613114558,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12176892828398475,[4, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t13460 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done) .done)
def c15299 : Cut := ⟨15299,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f15299 : AnnotatedLeaf := [⟨⟨21100281259172500,[0, 9, 2, 7, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨11206451932665209,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26772973052000676,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10675197664902984,[2, 7, 10, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2302690129186564,[0, 9, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15299 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)) .done)
def c15360 : Cut := ⟨15360,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-4305441243766195,0)]⟩
def f15360 : AnnotatedLeaf := [⟨⟨6298196679314267,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨10119251647683816,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17924992779374041,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13258236235633252,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24456916695922557,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 2 4 true (.side 4 true) .terminal .terminal)))⟩]
def t15360 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (2,0) .done (.branch (2,2) (.branch (1,3) .done .done) .done)) .done) .done)
def c15488 : Cut := ⟨15488,[(0,9432317002704587),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f15488 : AnnotatedLeaf := [⟨⟨15941945883958630,[7, 0, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6584680235557795,[0, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨5423116718421227,[0, 2, 5, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18237070112181524,[9, 5, 10, 1, 4, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25870781087808757,[7, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t15488 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c15782 : Cut := ⟨15782,[(63078619955586927,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-679924198342820),(-2128230407397427,0)]⟩
def f15782 : AnnotatedLeaf := [⟨⟨9255919803563361,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨3249370549865875,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25256236213860845,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26521023818562249,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7775043652075603,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t15782 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done))
def c15943 : Cut := ⟨15943,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,10878787173485113),(-8610882487532389,-6458161865649292),(0,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15943 : AnnotatedLeaf := [⟨⟨19989517554360701,[2, 7, 10, 1, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨5526197118882000,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨17511386423069390,[0, 6, 2, 1, 4, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16429451736653067,[0, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12601041204962775,[0, 9, 6, 2, 1, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t15943 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done .done)))))
def cuts : List Cut := [c13295,c13345,c13460,c15299,c15360,c15488,c15782,c15943]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13295,t13295,c13295.box),(f13345,t13345,c13345.box),(f13460,t13460,c13460.box),(f15299,t15299,c15299.box),(f15360,t15360,c15360.box),(f15488,t15488,c15488.box),(f15782,t15782,c15782.box),(f15943,t15943,c15943.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13295 : FifthStrict.CornerKernel.rawCheck f13295 t13295 c13295.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13295 : StrictCut c13295 := physical c13295 f13295 t13295 check13295
theorem check13345 : FifthStrict.CornerKernel.rawCheck f13345 t13345 c13345.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13345 : StrictCut c13345 := physical c13345 f13345 t13345 check13345
theorem check13460 : FifthStrict.CornerKernel.rawCheck f13460 t13460 c13460.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13460 : StrictCut c13460 := physical c13460 f13460 t13460 check13460
theorem check15299 : FifthStrict.CornerKernel.rawCheck f15299 t15299 c15299.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15299 : StrictCut c15299 := physical c15299 f15299 t15299 check15299
theorem check15360 : FifthStrict.CornerKernel.rawCheck f15360 t15360 c15360.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15360 : StrictCut c15360 := physical c15360 f15360 t15360 check15360
theorem check15488 : FifthStrict.CornerKernel.rawCheck f15488 t15488 c15488.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15488 : StrictCut c15488 := physical c15488 f15488 t15488 check15488
theorem check15782 : FifthStrict.CornerKernel.rawCheck f15782 t15782 c15782.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15782 : StrictCut c15782 := physical c15782 f15782 t15782 check15782
theorem check15943 : FifthStrict.CornerKernel.rawCheck f15943 t15943 c15943.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15943 : StrictCut c15943 := physical c15943 f15943 t15943 check15943
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13295
  · exact area13345
  · exact area13460
  · exact area15299
  · exact area15360
  · exact area15488
  · exact area15782
  · exact area15943
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0865
