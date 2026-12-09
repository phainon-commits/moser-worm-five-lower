import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0157
def c15944 : Cut := ⟨15944,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15944 : AnnotatedLeaf := [⟨⟨20448710697262890,[0, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨14783654199156566,[0, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15574658367257388,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10897332780577842,[0, 9, 6, 2, 7, 1, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10353237993673247,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t15944 : CornerProof.Search := (.branch (2,3) .done .done)
def c15984 : Cut := ⟨15984,[(61310060517579817,63668139768255964),(313919300246262037,314803579965265592),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f15984 : AnnotatedLeaf := [⟨⟨26080686202464747,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19997995922932798,[0, 9, 6, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6751784960081207,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11077930368227131,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8149196584222051,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t15984 : CornerProof.Search := (.branch (2,0) .done .done)
def c16012 : Cut := ⟨16012,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f16012 : AnnotatedLeaf := [⟨⟨44587070734021900,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3378491925095216,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8389507371691355,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7315319019675109,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8387204987444353,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t16012 : CornerProof.Search := (.branch (2,1) .done .done)
def c16022 : Cut := ⟨16022,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16022 : AnnotatedLeaf := [⟨⟨25830536149261317,[2, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3736276967641180,[2, 7, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36619093657394708,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5046876915823854,[2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨824810347806875,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t16022 : CornerProof.Search := (.branch (1,3) .done .done)
def c16061 : Cut := ⟨16061,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f16061 : AnnotatedLeaf := [⟨⟨5018391112795657,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12089909885026770,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2927370454325882,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,(.rotate 8 .terminal)⟩,⟨⟨41885966772937969,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10135955812841655,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t16061 : CornerProof.Search := (.branch (1,0) .done .done)
def c16096 : Cut := ⟨16096,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f16096 : AnnotatedLeaf := [⟨⟨4895774807408400,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7061288172083508,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨640095821764538,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11619966458050096,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨47840468778621391,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t16096 : CornerProof.Search := (.branch (2,0) .done .done)
def c16390 : Cut := ⟨16390,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,10611356628042660),(8159090380113834,8839014578456653),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-12916323731298583,-8610882487532389),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16390 : AnnotatedLeaf := [⟨⟨21958500895107089,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35888884301829998,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨778629141015936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5867106352076643,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7564473347898268,[0, 9, 2, 7, 11]⟩,.terminal⟩]
def t16390 : CornerProof.Search := (.branch (1,1) .done .done)
def c16391 : Cut := ⟨16391,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f16391 : AnnotatedLeaf := [⟨⟨2564388394810352,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14640410331507817,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨21231558738352153,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21095468244236331,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12525768329021281,[9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t16391 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c15944,c15984,c16012,c16022,c16061,c16096,c16390,c16391]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15944,t15944,c15944.box),(f15984,t15984,c15984.box),(f16012,t16012,c16012.box),(f16022,t16022,c16022.box),(f16061,t16061,c16061.box),(f16096,t16096,c16096.box),(f16390,t16390,c16390.box),(f16391,t16391,c16391.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15944 : FifthStrict.CornerKernel.rawCheck f15944 t15944 c15944.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15944 : StrictCut c15944 := physical c15944 f15944 t15944 check15944
theorem check15984 : FifthStrict.CornerKernel.rawCheck f15984 t15984 c15984.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15984 : StrictCut c15984 := physical c15984 f15984 t15984 check15984
theorem check16012 : FifthStrict.CornerKernel.rawCheck f16012 t16012 c16012.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16012 : StrictCut c16012 := physical c16012 f16012 t16012 check16012
theorem check16022 : FifthStrict.CornerKernel.rawCheck f16022 t16022 c16022.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16022 : StrictCut c16022 := physical c16022 f16022 t16022 check16022
theorem check16061 : FifthStrict.CornerKernel.rawCheck f16061 t16061 c16061.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16061 : StrictCut c16061 := physical c16061 f16061 t16061 check16061
theorem check16096 : FifthStrict.CornerKernel.rawCheck f16096 t16096 c16096.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16096 : StrictCut c16096 := physical c16096 f16096 t16096 check16096
theorem check16390 : FifthStrict.CornerKernel.rawCheck f16390 t16390 c16390.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16390 : StrictCut c16390 := physical c16390 f16390 t16390 check16390
theorem check16391 : FifthStrict.CornerKernel.rawCheck f16391 t16391 c16391.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16391 : StrictCut c16391 := physical c16391 f16391 t16391 check16391
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15944
  · exact area15984
  · exact area16012
  · exact area16022
  · exact area16061
  · exact area16096
  · exact area16390
  · exact area16391
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0157
