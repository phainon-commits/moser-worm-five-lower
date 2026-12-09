import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0108
def c17233 : Cut := ⟨17233,[(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17233 : AnnotatedLeaf := [⟨⟨62251407109267712,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨6789352273853952,[8, 5, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨3016834654806272,[8, 5, 1, 11, 4, 7, 12, 0]⟩,.terminal⟩]
def t17233 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c17418 : Cut := ⟨17418,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-609862329443764),(-5439393586742557,0),(0,2152720621883097)]⟩
def f17418 : AnnotatedLeaf := [⟨⟨14967985864216320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨34028146358683904,[3, 4, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨23061461815027712,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩]
def t17418 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c18426 : Cut := ⟨18426,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2753285359968147),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f18426 : AnnotatedLeaf := [⟨⟨35170538648561920,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14060368348199424,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨22826687041166592,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩]
def t18426 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)
def c18449 : Cut := ⟨18449,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f18449 : AnnotatedLeaf := [⟨⟨45568779736408832,[2, 1, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨3504277532030208,[2, 1, 11, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨22984536769488896,[12, 0, 6, 2, 1, 11, 4]⟩,.terminal⟩]
def t18449 : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)
def c18788 : Cut := ⟨18788,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f18788 : AnnotatedLeaf := [⟨⟨30891427888488448,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23993982783010560,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨17172183366428928,[11, 5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩]
def t18788 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def c18790 : Cut := ⟨18790,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f18790 : AnnotatedLeaf := [⟨⟨30787246243102464,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19330569640525312,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨21939778154300160,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,.terminal⟩]
def t18790 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def c19113 : Cut := ⟨19113,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19113 : AnnotatedLeaf := [⟨⟨7137766581303552,[0, 2, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨33175882337281792,[0, 8, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨31743945119342592,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩]
def t19113 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)
def c19119 : Cut := ⟨19119,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,14148475504056880),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f19119 : AnnotatedLeaf := [⟨⟨15490276185547264,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨44694934026608128,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨11872383825772544,[0, 8, 1, 4, 7]⟩,.terminal⟩]
def t19119 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def cuts : List Cut := [c17233,c17418,c18426,c18449,c18788,c18790,c19113,c19119]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17233,t17233,c17233.box),(f17418,t17418,c17418.box),(f18426,t18426,c18426.box),(f18449,t18449,c18449.box),(f18788,t18788,c18788.box),(f18790,t18790,c18790.box),(f19113,t19113,c19113.box),(f19119,t19119,c19119.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17233 : FifthStrict.CornerKernel.rawCheck f17233 t17233 c17233.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17233 : StrictCut c17233 := physical c17233 f17233 t17233 check17233
theorem check17418 : FifthStrict.CornerKernel.rawCheck f17418 t17418 c17418.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17418 : StrictCut c17418 := physical c17418 f17418 t17418 check17418
theorem check18426 : FifthStrict.CornerKernel.rawCheck f18426 t18426 c18426.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18426 : StrictCut c18426 := physical c18426 f18426 t18426 check18426
theorem check18449 : FifthStrict.CornerKernel.rawCheck f18449 t18449 c18449.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18449 : StrictCut c18449 := physical c18449 f18449 t18449 check18449
theorem check18788 : FifthStrict.CornerKernel.rawCheck f18788 t18788 c18788.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18788 : StrictCut c18788 := physical c18788 f18788 t18788 check18788
theorem check18790 : FifthStrict.CornerKernel.rawCheck f18790 t18790 c18790.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18790 : StrictCut c18790 := physical c18790 f18790 t18790 check18790
theorem check19113 : FifthStrict.CornerKernel.rawCheck f19113 t19113 c19113.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19113 : StrictCut c19113 := physical c19113 f19113 t19113 check19113
theorem check19119 : FifthStrict.CornerKernel.rawCheck f19119 t19119 c19119.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19119 : StrictCut c19119 := physical c19119 f19119 t19119 check19119
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17233
  · exact area17418
  · exact area18426
  · exact area18449
  · exact area18788
  · exact area18790
  · exact area19113
  · exact area19119
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0108
