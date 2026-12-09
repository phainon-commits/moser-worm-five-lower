import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0199
def c15430 : Cut := ⟨15430,[(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15430 : AnnotatedLeaf := [⟨⟨3898823335187887,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8234495185275517,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨279024441773589,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32728679011077074,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨13718971744358615,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13197600320255251,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t15430 : CornerProof.Search := (.branch (2,1) .done .done)
def c15605 : Cut := ⟨15605,[(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,10611356628042660),(-8839014578456656,-8159090380113836),(8610882487532388,10763603109415485),(-11558711371827934,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f15605 : AnnotatedLeaf := [⟨⟨15321671360349627,[7, 12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11359331413846304,[9, 2, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14049012328190707,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2405751800096003,[9, 8, 5, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10144731491046752,[9, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18777095644398540,[9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t15605 : CornerProof.Search := (.branch (1,0) .done .done)
def c15845 : Cut := ⟨15845,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f15845 : AnnotatedLeaf := [⟨⟨2243066793575821,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9858759976352941,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18316164112040186,[2, 7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3318895103300587,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24312711627570019,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14007996425088378,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15845 : CornerProof.Search := (.branch (1,3) .done .done)
def c15871 : Cut := ⟨15871,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2199356296744444),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f15871 : AnnotatedLeaf := [⟨⟨4312444665445928,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6058037431056535,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20062984883168387,[0, 9, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨25399898808188549,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5780782579398304,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10443445670670230,[0, 2, 7, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t15871 : CornerProof.Search := (.branch (1,3) .done .done)
def c15910 : Cut := ⟨15910,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f15910 : AnnotatedLeaf := [⟨⟨4696534772155770,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2472059126072110,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨262882171893831,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26976676123351009,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17095419838197020,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20554022006258193,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t15910 : CornerProof.Search := (.branch (0,3) .done .done)
def c15929 : Cut := ⟨15929,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-1618631896601796),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15929 : AnnotatedLeaf := [⟨⟨9680058224002791,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1335135920551158,[2, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6007977939614476,[2, 7, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨33397429289055510,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨1570593980960471,[0, 9, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20066398683743528,[0, 2, 1, 3, 5]⟩,.terminal⟩]
def t15929 : CornerProof.Search := (.branch (1,1) .done .done)
def c16011 : Cut := ⟨16011,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f16011 : AnnotatedLeaf := [⟨⟨2209273367239101,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12282727143588199,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12950109303357551,[0, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32033380258896633,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5672802257119836,[0, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6909301707726613,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t16011 : CornerProof.Search := (.branch (0,0) .done .done)
def c16097 : Cut := ⟨16097,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16097 : AnnotatedLeaf := [⟨⟨5281975768891789,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2400334723948679,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3630754602058462,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10603096969820725,[6, 2, 7, 10, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨35569810645786857,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨14571621327421422,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t16097 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c15430,c15605,c15845,c15871,c15910,c15929,c16011,c16097]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15430,t15430,c15430.box),(f15605,t15605,c15605.box),(f15845,t15845,c15845.box),(f15871,t15871,c15871.box),(f15910,t15910,c15910.box),(f15929,t15929,c15929.box),(f16011,t16011,c16011.box),(f16097,t16097,c16097.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15430 : FifthStrict.CornerKernel.rawCheck f15430 t15430 c15430.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15430 : StrictCut c15430 := physical c15430 f15430 t15430 check15430
theorem check15605 : FifthStrict.CornerKernel.rawCheck f15605 t15605 c15605.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15605 : StrictCut c15605 := physical c15605 f15605 t15605 check15605
theorem check15845 : FifthStrict.CornerKernel.rawCheck f15845 t15845 c15845.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15845 : StrictCut c15845 := physical c15845 f15845 t15845 check15845
theorem check15871 : FifthStrict.CornerKernel.rawCheck f15871 t15871 c15871.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15871 : StrictCut c15871 := physical c15871 f15871 t15871 check15871
theorem check15910 : FifthStrict.CornerKernel.rawCheck f15910 t15910 c15910.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15910 : StrictCut c15910 := physical c15910 f15910 t15910 check15910
theorem check15929 : FifthStrict.CornerKernel.rawCheck f15929 t15929 c15929.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15929 : StrictCut c15929 := physical c15929 f15929 t15929 check15929
theorem check16011 : FifthStrict.CornerKernel.rawCheck f16011 t16011 c16011.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16011 : StrictCut c16011 := physical c16011 f16011 t16011 check16011
theorem check16097 : FifthStrict.CornerKernel.rawCheck f16097 t16097 c16097.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16097 : StrictCut c16097 := physical c16097 f16097 t16097 check16097
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15430
  · exact area15605
  · exact area15845
  · exact area15871
  · exact area15910
  · exact area15929
  · exact area16011
  · exact area16097
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0199
