import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0937
def c16888 : Cut := ⟨16888,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16888 : AnnotatedLeaf := [⟨⟨1361282811181355,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨7644495323690020,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5700724718924721,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨57351091184131838,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16888 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))) .done)
def c17060 : Cut := ⟨17060,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f17060 : AnnotatedLeaf := [⟨⟨10789496357314668,[0, 9, 5, 10, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38891660362185592,[0, 9, 2, 10, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3580018277266359,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18796419041161315,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17060 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,0) (.branch (1,3) .done (.branch (2,3) (.branch (2,0) .done .done) .done)) .done) .done))
def c17242 : Cut := ⟨17242,[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(0,21222713256085320),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,8610882487532388),(-8159090380113836,0),(0,4305441243766194)]⟩
def f17242 : AnnotatedLeaf := [⟨⟨642926388813632,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨92097675631004,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨120513083436702,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨71202056890046597,[0, 8, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t17242 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (0,0) .done (.branch (0,2) (.branch (1,2) (.branch (0,3) .done .done) .done) .done)) .done) .done)
def c17320 : Cut := ⟨17320,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17320 : AnnotatedLeaf := [⟨⟨23651408462606489,[0, 8, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19723888907270114,[8, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨15542555700307175,[9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13139740967744157,[9, 1, 3, 4, 7]⟩,.terminal⟩]
def t17320 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (1,3) .done .done))))) .done)
def c17373 : Cut := ⟨17373,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17373 : AnnotatedLeaf := [⟨⟨23574056076558654,[9, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18535489630065911,[2, 7, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨3819397928115998,[9, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨26128650403187371,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17373 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) .done .done))))) .done)
def c17516 : Cut := ⟨17516,[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f17516 : AnnotatedLeaf := [⟨⟨8619385932147210,[0, 6, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38640135115630485,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18881432590607262,[0, 6, 7, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5916640399542978,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17516 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done) .done))
def c17727 : Cut := ⟨17727,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f17727 : AnnotatedLeaf := [⟨⟨14752216912029699,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨24134542597012591,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20151940847699337,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13018893681186306,[6, 2, 7, 10, 1, 3, 4, 0]⟩,.terminal⟩]
def t17727 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,3) (.branch (0,3) .done .done) .done)) .done)) .done)
def c17796 : Cut := ⟨17796,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-4079545190056918,-1359848396685640),(-3229080932824647,-17579891217433)]⟩
def f17796 : AnnotatedLeaf := [⟨⟨16976257978763716,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12304210466732261,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8828166469803831,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨33948959122628127,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t17796 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)) .done)
def cuts : List Cut := [c16888,c17060,c17242,c17320,c17373,c17516,c17727,c17796]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16888,t16888,c16888.box),(f17060,t17060,c17060.box),(f17242,t17242,c17242.box),(f17320,t17320,c17320.box),(f17373,t17373,c17373.box),(f17516,t17516,c17516.box),(f17727,t17727,c17727.box),(f17796,t17796,c17796.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16888 : FifthStrict.CornerKernel.rawCheck f16888 t16888 c16888.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16888 : StrictCut c16888 := physical c16888 f16888 t16888 check16888
theorem check17060 : FifthStrict.CornerKernel.rawCheck f17060 t17060 c17060.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17060 : StrictCut c17060 := physical c17060 f17060 t17060 check17060
theorem check17242 : FifthStrict.CornerKernel.rawCheck f17242 t17242 c17242.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17242 : StrictCut c17242 := physical c17242 f17242 t17242 check17242
theorem check17320 : FifthStrict.CornerKernel.rawCheck f17320 t17320 c17320.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17320 : StrictCut c17320 := physical c17320 f17320 t17320 check17320
theorem check17373 : FifthStrict.CornerKernel.rawCheck f17373 t17373 c17373.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17373 : StrictCut c17373 := physical c17373 f17373 t17373 check17373
theorem check17516 : FifthStrict.CornerKernel.rawCheck f17516 t17516 c17516.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17516 : StrictCut c17516 := physical c17516 f17516 t17516 check17516
theorem check17727 : FifthStrict.CornerKernel.rawCheck f17727 t17727 c17727.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17727 : StrictCut c17727 := physical c17727 f17727 t17727 check17727
theorem check17796 : FifthStrict.CornerKernel.rawCheck f17796 t17796 c17796.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17796 : StrictCut c17796 := physical c17796 f17796 t17796 check17796
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16888
  · exact area17060
  · exact area17242
  · exact area17320
  · exact area17373
  · exact area17516
  · exact area17727
  · exact area17796
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0937
