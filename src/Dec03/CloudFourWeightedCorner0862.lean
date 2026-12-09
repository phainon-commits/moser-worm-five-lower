import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0862
def c9536 : Cut := ⟨9536,[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]⟩
def f9536 : AnnotatedLeaf := [⟨⟨15459801660837475,[2, 10, 1, 11, 7, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨23544732454837701,[2, 10, 1, 11, 7, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨24163722535891032,[0, 8, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨6337046236611243,[0, 9, 2, 10, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨2552291149750483,[0, 9, 5, 10, 3, 7]⟩,(.rotate 5 .terminal)⟩]
def t9536 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,1) (.branch (0,3) .done (.branch (2,1) .done .done)) .done) .done))
def c9632 : Cut := ⟨9632,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9632 : AnnotatedLeaf := [⟨⟨777069093327,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨20170792391165560,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15024308173532458,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22136904667168988,[2, 7, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14724811736967601,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9632 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done))) .done)
def c10177 : Cut := ⟨10177,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10177 : AnnotatedLeaf := [⟨⟨22080465794948468,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16661522585739439,[2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6027685835699037,[2, 7, 1, 11, 4, 12, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨4033020447861591,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨23254899373679398,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10177 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)) .done)
def c10192 : Cut := ⟨10192,[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10192 : AnnotatedLeaf := [⟨⟨2478623287137213,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5523675180671941,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20038414272446184,[0, 6, 2, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3602699777686783,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40414181519985812,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t10192 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (0,1) .done .done) .done) .done) .done))
def c10224 : Cut := ⟨10224,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-9695806843525345,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10224 : AnnotatedLeaf := [⟨⟨18824199549505945,[0, 2, 3, 1, 5]⟩,.terminal⟩,⟨⟨11181651077891641,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5090589219141959,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24056814574727037,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12904339616661352,[0, 7, 8, 1, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t10224 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done))
def c10269 : Cut := ⟨10269,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10269 : AnnotatedLeaf := [⟨⟨11913359772434592,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨22178421680917161,[0, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8412805889297319,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11525433247360577,[0, 9, 7, 8, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨18027573447918284,[0, 6, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t10269 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) (.branch (2,3) .done .done)) .done))
def c10529 : Cut := ⟨10529,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f10529 : AnnotatedLeaf := [⟨⟨8988591822232577,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6413624435868734,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨29458672063698544,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4774811585077517,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22421894131050561,[0, 9, 6, 2, 7, 1, 3, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def t10529 : CornerProof.Search := (.branch (2,3) (.branch (0,3) (.branch (1,3) .done .done) .done) (.branch (0,0) .done (.branch (0,3) .done .done)))
def c10578 : Cut := ⟨10578,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f10578 : AnnotatedLeaf := [⟨⟨7391530863417662,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12655082946684257,[8, 1, 11, 6, 4, 0, 12]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨13235104712647420,[2, 3, 1, 11, 4, 7, 0, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12753955477207835,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26021920037970759,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t10578 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (1,1) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done) .done)
def cuts : List Cut := [c9536,c9632,c10177,c10192,c10224,c10269,c10529,c10578]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9536,t9536,c9536.box),(f9632,t9632,c9632.box),(f10177,t10177,c10177.box),(f10192,t10192,c10192.box),(f10224,t10224,c10224.box),(f10269,t10269,c10269.box),(f10529,t10529,c10529.box),(f10578,t10578,c10578.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9536 : FifthStrict.CornerKernel.rawCheck f9536 t9536 c9536.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9536 : StrictCut c9536 := physical c9536 f9536 t9536 check9536
theorem check9632 : FifthStrict.CornerKernel.rawCheck f9632 t9632 c9632.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9632 : StrictCut c9632 := physical c9632 f9632 t9632 check9632
theorem check10177 : FifthStrict.CornerKernel.rawCheck f10177 t10177 c10177.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10177 : StrictCut c10177 := physical c10177 f10177 t10177 check10177
theorem check10192 : FifthStrict.CornerKernel.rawCheck f10192 t10192 c10192.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10192 : StrictCut c10192 := physical c10192 f10192 t10192 check10192
theorem check10224 : FifthStrict.CornerKernel.rawCheck f10224 t10224 c10224.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10224 : StrictCut c10224 := physical c10224 f10224 t10224 check10224
theorem check10269 : FifthStrict.CornerKernel.rawCheck f10269 t10269 c10269.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10269 : StrictCut c10269 := physical c10269 f10269 t10269 check10269
theorem check10529 : FifthStrict.CornerKernel.rawCheck f10529 t10529 c10529.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10529 : StrictCut c10529 := physical c10529 f10529 t10529 check10529
theorem check10578 : FifthStrict.CornerKernel.rawCheck f10578 t10578 c10578.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10578 : StrictCut c10578 := physical c10578 f10578 t10578 check10578
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9536
  · exact area9632
  · exact area10177
  · exact area10192
  · exact area10224
  · exact area10269
  · exact area10529
  · exact area10578
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0862
