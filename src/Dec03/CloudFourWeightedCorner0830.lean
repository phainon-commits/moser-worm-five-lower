import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0830
def c4735 : Cut := ⟨4735,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4735 : AnnotatedLeaf := [⟨⟨2889123364274460,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨17303992057349277,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨29153219706398985,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22711258909905211,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩]
def t4735 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)) .done)
def c5176 : Cut := ⟨5176,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5176 : AnnotatedLeaf := [⟨⟨39927846835068739,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2154384431729432,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23612939507223024,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6362423263906738,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t5176 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done) .done)
def c5265 : Cut := ⟨5265,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5265 : AnnotatedLeaf := [⟨⟨19243773121363,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6411685077782797,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23822539772069421,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41804125414954353,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5265 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done .done)))))
def c5350 : Cut := ⟨5350,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5350 : AnnotatedLeaf := [⟨⟨12593060033789540,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21522054893490793,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5875262551145796,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32067216559501804,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩]
def t5350 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done (.branch (1,3) (.branch (1,1) .done .done) .done))) .done)
def c5493 : Cut := ⟨5493,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f5493 : AnnotatedLeaf := [⟨⟨14345075004526372,[0, 2, 7, 10, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26188514915565359,[0, 9, 2, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5990084597862978,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25533919519973225,[0, 9, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5493 : CornerProof.Search := (.branch (1,1) (.branch (0,0) (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done) .done)
def c5499 : Cut := ⟨5499,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f5499 : AnnotatedLeaf := [⟨⟨29493638227378230,[0, 9, 2, 10, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1918207164474027,[0, 2, 10, 3, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29718000066824049,[0, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10927748579251628,[0, 9, 2, 7, 10, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t5499 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done))
def c5521 : Cut := ⟨5521,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f5521 : AnnotatedLeaf := [⟨⟨20066580248813923,[0, 6, 2, 10, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38298534955925670,[0, 2, 7, 10, 11, 4, 5]⟩,.terminal⟩,⟨⟨3050728656754850,[0, 2, 10, 11, 4, 5]⟩,.terminal⟩,⟨⟨10641750176433491,[0, 2, 7, 10, 3, 4, 5]⟩,.terminal⟩]
def t5521 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)) .done)
def c6055 : Cut := ⟨6055,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f6055 : AnnotatedLeaf := [⟨⟨15086633467771149,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5157940155252517,[12, 0, 9, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨8667684119818200,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨43145336295086068,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t6055 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) .done .done)))))
def cuts : List Cut := [c4735,c5176,c5265,c5350,c5493,c5499,c5521,c6055]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4735,t4735,c4735.box),(f5176,t5176,c5176.box),(f5265,t5265,c5265.box),(f5350,t5350,c5350.box),(f5493,t5493,c5493.box),(f5499,t5499,c5499.box),(f5521,t5521,c5521.box),(f6055,t6055,c6055.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4735 : FifthStrict.CornerKernel.rawCheck f4735 t4735 c4735.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4735 : StrictCut c4735 := physical c4735 f4735 t4735 check4735
theorem check5176 : FifthStrict.CornerKernel.rawCheck f5176 t5176 c5176.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5176 : StrictCut c5176 := physical c5176 f5176 t5176 check5176
theorem check5265 : FifthStrict.CornerKernel.rawCheck f5265 t5265 c5265.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5265 : StrictCut c5265 := physical c5265 f5265 t5265 check5265
theorem check5350 : FifthStrict.CornerKernel.rawCheck f5350 t5350 c5350.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5350 : StrictCut c5350 := physical c5350 f5350 t5350 check5350
theorem check5493 : FifthStrict.CornerKernel.rawCheck f5493 t5493 c5493.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5493 : StrictCut c5493 := physical c5493 f5493 t5493 check5493
theorem check5499 : FifthStrict.CornerKernel.rawCheck f5499 t5499 c5499.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5499 : StrictCut c5499 := physical c5499 f5499 t5499 check5499
theorem check5521 : FifthStrict.CornerKernel.rawCheck f5521 t5521 c5521.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5521 : StrictCut c5521 := physical c5521 f5521 t5521 check5521
theorem check6055 : FifthStrict.CornerKernel.rawCheck f6055 t6055 c6055.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6055 : StrictCut c6055 := physical c6055 f6055 t6055 check6055
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4735
  · exact area5176
  · exact area5265
  · exact area5350
  · exact area5493
  · exact area5499
  · exact area5521
  · exact area6055
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0830
