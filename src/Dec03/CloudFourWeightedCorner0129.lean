import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0129
def c29876 : Cut := ⟨29876,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]⟩
def f29876 : AnnotatedLeaf := [⟨⟨7721475612043,[0, 6, 7, 12, 1, 3, 4, 10]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9368695928381719,[0, 2, 8, 1, 5, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31045718842036226,[0, 11, 7, 12, 1, 5, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨31635457791897945,[0, 6, 7, 12, 1, 5, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t29876 : CornerProof.Search := (.branch (1,0) .done .done)
def c29877 : Cut := ⟨29877,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29877 : AnnotatedLeaf := [⟨⟨14581035450481317,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7552829705392868,[0, 7, 12, 3, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3841351427061157,[0, 7, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨46082377454992592,[0, 7, 1, 5, 10]⟩,.terminal⟩]
def t29877 : CornerProof.Search := (.branch (2,1) .done .done)
def c29888 : Cut := ⟨29888,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-6004658030084367,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f29888 : AnnotatedLeaf := [⟨⟨10711587830756048,[11, 0, 2, 7, 1, 10]⟩,(.rotate 5 .terminal)⟩,⟨⟨13390093476956298,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12836451563244835,[11, 0, 2, 1, 5]⟩,.terminal⟩,⟨⟨35119461166970753,[2, 1, 10, 11, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t29888 : CornerProof.Search := (.branch (2,3) .done .done)
def c29909 : Cut := ⟨29909,[(70742377520284405,75458536021636699),(328952055469322472,332489174345336692),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]⟩
def f29909 : AnnotatedLeaf := [⟨⟨12654980493440618,[0, 11, 6, 7, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨10980598501022806,[0, 6, 2, 9, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26943304594227381,[0, 11, 6, 7, 1, 5, 10]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21478710449237128,[0, 6, 2, 9, 8, 3, 5, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩]
def t29909 : CornerProof.Search := (.branch (1,1) .done .done)
def c29932 : Cut := ⟨29932,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f29932 : AnnotatedLeaf := [⟨⟨3277853403579593,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6023521483224397,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3096429675614659,[6, 2, 7, 10, 1, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨59659789475509285,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29932 : CornerProof.Search := (.branch (0,3) .done .done)
def c29956 : Cut := ⟨29956,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f29956 : AnnotatedLeaf := [⟨⟨14000970953784868,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9133580852751331,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19366935186071797,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29556107045319937,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t29956 : CornerProof.Search := (.branch (2,3) .done .done)
def c29993 : Cut := ⟨29993,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7938157293193922),(-14958332363542032,-14278408165199213),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1188542455643556)]⟩
def f29993 : AnnotatedLeaf := [⟨⟨5784899229745691,[4, 0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨44043370634030373,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2055631444655491,[6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨20173692729496379,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29993 : CornerProof.Search := (.branch (1,0) .done .done)
def c30060 : Cut := ⟨30060,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f30060 : AnnotatedLeaf := [⟨⟨10143972436351157,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8831090350797108,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10382631223030040,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨42699900027749630,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30060 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c29876,c29877,c29888,c29909,c29932,c29956,c29993,c30060]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29876,t29876,c29876.box),(f29877,t29877,c29877.box),(f29888,t29888,c29888.box),(f29909,t29909,c29909.box),(f29932,t29932,c29932.box),(f29956,t29956,c29956.box),(f29993,t29993,c29993.box),(f30060,t30060,c30060.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29876 : FifthStrict.CornerKernel.rawCheck f29876 t29876 c29876.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29876 : StrictCut c29876 := physical c29876 f29876 t29876 check29876
theorem check29877 : FifthStrict.CornerKernel.rawCheck f29877 t29877 c29877.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29877 : StrictCut c29877 := physical c29877 f29877 t29877 check29877
theorem check29888 : FifthStrict.CornerKernel.rawCheck f29888 t29888 c29888.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29888 : StrictCut c29888 := physical c29888 f29888 t29888 check29888
theorem check29909 : FifthStrict.CornerKernel.rawCheck f29909 t29909 c29909.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29909 : StrictCut c29909 := physical c29909 f29909 t29909 check29909
theorem check29932 : FifthStrict.CornerKernel.rawCheck f29932 t29932 c29932.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29932 : StrictCut c29932 := physical c29932 f29932 t29932 check29932
theorem check29956 : FifthStrict.CornerKernel.rawCheck f29956 t29956 c29956.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29956 : StrictCut c29956 := physical c29956 f29956 t29956 check29956
theorem check29993 : FifthStrict.CornerKernel.rawCheck f29993 t29993 c29993.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29993 : StrictCut c29993 := physical c29993 f29993 t29993 check29993
theorem check30060 : FifthStrict.CornerKernel.rawCheck f30060 t30060 c30060.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30060 : StrictCut c30060 := physical c30060 f30060 t30060 check30060
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29876
  · exact area29877
  · exact area29888
  · exact area29909
  · exact area29932
  · exact area29956
  · exact area29993
  · exact area30060
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0129
