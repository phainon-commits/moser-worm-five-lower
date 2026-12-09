import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0094
def c8265 : Cut := ⟨8265,[(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f8265 : AnnotatedLeaf := [⟨⟨43853142044534757,[0, 9, 2, 3, 6, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15811683536221838,[4, 0, 9, 8, 3, 6]⟩,.terminal⟩,⟨⟨3237860213909444,[0, 8, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9154908243261895,[0, 9, 2, 8, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩]
def t8265 : CornerProof.Search := (.branch (0,3) .done .done)
def c8313 : Cut := ⟨8313,[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8313 : AnnotatedLeaf := [⟨⟨1709494000667832,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25470948100313104,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26909859782530618,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17967292154416381,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t8313 : CornerProof.Search := (.branch (1,0) .done .done)
def c8455 : Cut := ⟨8455,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8476337448664696,-8341792409797002),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8455 : AnnotatedLeaf := [⟨⟨37640612123054588,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11693508738375548,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13794995257976174,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8928477918521624,[0, 9, 6, 2, 7, 1, 11, 3, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t8455 : CornerProof.Search := (.branch (1,1) .done .done)
def c8504 : Cut := ⟨8504,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8504 : AnnotatedLeaf := [⟨⟨8010183297987046,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨34306589859229020,[2, 7, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20367829599145253,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9372991281566616,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t8504 : CornerProof.Search := (.branch (2,0) .done .done)
def c8715 : Cut := ⟨8715,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8715 : AnnotatedLeaf := [⟨⟨25562677752248679,[4, 8, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14473010293906347,[4, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5785448591057188,[4, 8, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26236457400715721,[4, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t8715 : CornerProof.Search := (.branch (1,1) .done .done)
def c8721 : Cut := ⟨8721,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8721 : AnnotatedLeaf := [⟨⟨13648053971062151,[4, 9, 8, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18301303530306556,[4, 9, 8, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29921736068494856,[4, 7, 8, 2, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10186500468064372,[4, 9, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t8721 : CornerProof.Search := (.branch (1,0) .done .done)
def c9067 : Cut := ⟨9067,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9067 : AnnotatedLeaf := [⟨⟨5517404002739145,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨12597229574410951,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10318033319357295,[6, 2, 7, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨43624927141420543,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9067 : CornerProof.Search := (.branch (2,3) .done .done)
def c9074 : Cut := ⟨9074,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,7074237752028440),(-5439393586742557,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f9074 : AnnotatedLeaf := [⟨⟨22331373579980265,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7746883039922423,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16279067393780724,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25700270024244523,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t9074 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c8265,c8313,c8455,c8504,c8715,c8721,c9067,c9074]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8265,t8265,c8265.box),(f8313,t8313,c8313.box),(f8455,t8455,c8455.box),(f8504,t8504,c8504.box),(f8715,t8715,c8715.box),(f8721,t8721,c8721.box),(f9067,t9067,c9067.box),(f9074,t9074,c9074.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8265 : FifthStrict.CornerKernel.rawCheck f8265 t8265 c8265.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8265 : StrictCut c8265 := physical c8265 f8265 t8265 check8265
theorem check8313 : FifthStrict.CornerKernel.rawCheck f8313 t8313 c8313.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8313 : StrictCut c8313 := physical c8313 f8313 t8313 check8313
theorem check8455 : FifthStrict.CornerKernel.rawCheck f8455 t8455 c8455.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8455 : StrictCut c8455 := physical c8455 f8455 t8455 check8455
theorem check8504 : FifthStrict.CornerKernel.rawCheck f8504 t8504 c8504.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8504 : StrictCut c8504 := physical c8504 f8504 t8504 check8504
theorem check8715 : FifthStrict.CornerKernel.rawCheck f8715 t8715 c8715.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8715 : StrictCut c8715 := physical c8715 f8715 t8715 check8715
theorem check8721 : FifthStrict.CornerKernel.rawCheck f8721 t8721 c8721.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8721 : StrictCut c8721 := physical c8721 f8721 t8721 check8721
theorem check9067 : FifthStrict.CornerKernel.rawCheck f9067 t9067 c9067.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9067 : StrictCut c9067 := physical c9067 f9067 t9067 check9067
theorem check9074 : FifthStrict.CornerKernel.rawCheck f9074 t9074 c9074.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9074 : StrictCut c9074 := physical c9074 f9074 t9074 check9074
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8265
  · exact area8313
  · exact area8455
  · exact area8504
  · exact area8715
  · exact area8721
  · exact area9067
  · exact area9074
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0094
