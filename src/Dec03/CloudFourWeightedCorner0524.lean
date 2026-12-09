import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0524
def c11878 : Cut := ⟨11878,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f11878 : AnnotatedLeaf := [⟨⟨8919746411621672,[4, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨21007902558924748,[9, 0, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2095434834622944,[9, 0, 7, 10, 1, 8, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40034510232758570,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11878 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)
def c11879 : Cut := ⟨11879,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f11879 : AnnotatedLeaf := [⟨⟨20617388826554189,[4, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨19904579108832320,[9, 0, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5099096415850767,[5, 12, 2, 1, 11]⟩,.terminal⟩,⟨⟨26436529686690657,[5, 12, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t11879 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def c11884 : Cut := ⟨11884,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11884 : AnnotatedLeaf := [⟨⟨23738253427862504,[0, 2, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨32329479972835632,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨5128091738074187,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10861768899155611,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t11884 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)
def c11888 : Cut := ⟨11888,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11888 : AnnotatedLeaf := [⟨⟨37014614440981068,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18301961416140122,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9756636927663440,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6984381253143303,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11888 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def c11906 : Cut := ⟨11906,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11906 : AnnotatedLeaf := [⟨⟨28785374912207400,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14737732542994541,[0, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨4649411555613162,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23885075027112830,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t11906 : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (2,3) .done .done) .done) .done)
def c11924 : Cut := ⟨11924,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f11924 : AnnotatedLeaf := [⟨⟨14414869773938727,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2336098623855933,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26428242748709390,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28878382891423885,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t11924 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)
def c12026 : Cut := ⟨12026,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12026 : AnnotatedLeaf := [⟨⟨13061644659095475,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9766417809305367,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20518302480432840,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨28711229089094253,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t12026 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (0,0) .done .done) .done))
def c12036 : Cut := ⟨12036,[(63668139768255964,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(13598483966856391,14278408165199210),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f12036 : AnnotatedLeaf := [⟨⟨4965650862682605,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22824505417328753,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28032006713702964,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16235431044213612,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12036 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,1) .done .done) .done) .done)
def cuts : List Cut := [c11878,c11879,c11884,c11888,c11906,c11924,c12026,c12036]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11878,t11878,c11878.box),(f11879,t11879,c11879.box),(f11884,t11884,c11884.box),(f11888,t11888,c11888.box),(f11906,t11906,c11906.box),(f11924,t11924,c11924.box),(f12026,t12026,c12026.box),(f12036,t12036,c12036.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11878 : FifthStrict.CornerKernel.rawCheck f11878 t11878 c11878.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11878 : StrictCut c11878 := physical c11878 f11878 t11878 check11878
theorem check11879 : FifthStrict.CornerKernel.rawCheck f11879 t11879 c11879.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11879 : StrictCut c11879 := physical c11879 f11879 t11879 check11879
theorem check11884 : FifthStrict.CornerKernel.rawCheck f11884 t11884 c11884.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11884 : StrictCut c11884 := physical c11884 f11884 t11884 check11884
theorem check11888 : FifthStrict.CornerKernel.rawCheck f11888 t11888 c11888.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11888 : StrictCut c11888 := physical c11888 f11888 t11888 check11888
theorem check11906 : FifthStrict.CornerKernel.rawCheck f11906 t11906 c11906.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11906 : StrictCut c11906 := physical c11906 f11906 t11906 check11906
theorem check11924 : FifthStrict.CornerKernel.rawCheck f11924 t11924 c11924.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11924 : StrictCut c11924 := physical c11924 f11924 t11924 check11924
theorem check12026 : FifthStrict.CornerKernel.rawCheck f12026 t12026 c12026.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12026 : StrictCut c12026 := physical c12026 f12026 t12026 check12026
theorem check12036 : FifthStrict.CornerKernel.rawCheck f12036 t12036 c12036.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12036 : StrictCut c12036 := physical c12036 f12036 t12036 check12036
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11878
  · exact area11879
  · exact area11884
  · exact area11888
  · exact area11906
  · exact area11924
  · exact area12026
  · exact area12036
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0524
