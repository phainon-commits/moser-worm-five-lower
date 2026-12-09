import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0705
def c17118 : Cut := ⟨17118,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f17118 : AnnotatedLeaf := [⟨⟨16732489732206791,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18720702074267765,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32633074036842547,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3971328194610831,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t17118 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done))
def c17236 : Cut := ⟨17236,[(0,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f17236 : AnnotatedLeaf := [⟨⟨3185810278733086,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨59961105642756984,[0, 8, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨4263920077078391,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨4646758039359474,[8, 1, 4, 7, 0]⟩,.terminal⟩]
def t17236 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done)
def c17298 : Cut := ⟨17298,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f17298 : AnnotatedLeaf := [⟨⟨1745134407254931,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3754853851465999,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨41505282180179953,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25052323599027051,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t17298 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (1,3) .done .done) .done)))
def c17514 : Cut := ⟨17514,[(63668139768255964,66026219018932111),(313035020527258482,313919300246262037),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-11839963420357035,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f17514 : AnnotatedLeaf := [⟨⟨23417824043757350,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1047851156206006,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16290221116704261,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31301697721260317,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17514 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))
def c17589 : Cut := ⟨17589,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f17589 : AnnotatedLeaf := [⟨⟨16418818901658012,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32218830677112763,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8573851432864099,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14846093026293060,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17589 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (2,1) .done .done))))
def c17738 : Cut := ⟨17738,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f17738 : AnnotatedLeaf := [⟨⟨10517445360982668,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨8009248847097378,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11590812831813446,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨41940086998034442,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t17738 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done)
def c17752 : Cut := ⟨17752,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(1768559438007110,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f17752 : AnnotatedLeaf := [⟨⟨30518487518703420,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29853274292514609,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨7604613390945066,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4081218835764839,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t17752 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)
def c17786 : Cut := ⟨17786,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17786 : AnnotatedLeaf := [⟨⟨7548147050192460,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12639137707281795,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨35325508379238242,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨16544800901215437,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17786 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done)))
def cuts : List Cut := [c17118,c17236,c17298,c17514,c17589,c17738,c17752,c17786]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17118,t17118,c17118.box),(f17236,t17236,c17236.box),(f17298,t17298,c17298.box),(f17514,t17514,c17514.box),(f17589,t17589,c17589.box),(f17738,t17738,c17738.box),(f17752,t17752,c17752.box),(f17786,t17786,c17786.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17118 : FifthStrict.CornerKernel.rawCheck f17118 t17118 c17118.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17118 : StrictCut c17118 := physical c17118 f17118 t17118 check17118
theorem check17236 : FifthStrict.CornerKernel.rawCheck f17236 t17236 c17236.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17236 : StrictCut c17236 := physical c17236 f17236 t17236 check17236
theorem check17298 : FifthStrict.CornerKernel.rawCheck f17298 t17298 c17298.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17298 : StrictCut c17298 := physical c17298 f17298 t17298 check17298
theorem check17514 : FifthStrict.CornerKernel.rawCheck f17514 t17514 c17514.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17514 : StrictCut c17514 := physical c17514 f17514 t17514 check17514
theorem check17589 : FifthStrict.CornerKernel.rawCheck f17589 t17589 c17589.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17589 : StrictCut c17589 := physical c17589 f17589 t17589 check17589
theorem check17738 : FifthStrict.CornerKernel.rawCheck f17738 t17738 c17738.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17738 : StrictCut c17738 := physical c17738 f17738 t17738 check17738
theorem check17752 : FifthStrict.CornerKernel.rawCheck f17752 t17752 c17752.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17752 : StrictCut c17752 := physical c17752 f17752 t17752 check17752
theorem check17786 : FifthStrict.CornerKernel.rawCheck f17786 t17786 c17786.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17786 : StrictCut c17786 := physical c17786 f17786 t17786 check17786
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17118
  · exact area17236
  · exact area17298
  · exact area17514
  · exact area17589
  · exact area17738
  · exact area17752
  · exact area17786
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0705
