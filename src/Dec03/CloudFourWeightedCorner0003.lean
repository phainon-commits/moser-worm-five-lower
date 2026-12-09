import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0003
def c32476 : Cut := ⟨32476,[(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,3399620991714097),(-2152720621883098,0)]⟩
def f32476 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t32476 : CornerProof.Search := (.branch (1,3) .done .done)
def c33642 : Cut := ⟨33642,[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(14148475504056880,17685594380071100),(-10878787173485114,-5439393586742557),(2955172003487972,8610882487532388),(-10878787173485114,0),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(0,2152720621883097)]⟩
def f33642 : AnnotatedLeaf := [⟨⟨72057594037927936,[8, 12, 9, 2, 6, 1, 7]⟩,.terminal⟩]
def t33642 : CornerProof.Search := (.branch (0,1) .done .done)
def c33705 : Cut := ⟨33705,[(73100456770960552,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f33705 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33705 : CornerProof.Search := (.branch (2,1) .done .done)
def c34119 : Cut := ⟨34119,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-6458161865649292,-5511421637166929),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-367532640694212)]⟩
def f34119 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 10, 1, 11, 4, 0, 9, 8, 2]⟩,(.rotate 4 .terminal)⟩]
def t34119 : CornerProof.Search := (.branch (2,3) .done .done)
def c34898 : Cut := ⟨34898,[(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7516377611530217),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f34898 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t34898 : CornerProof.Search := (.branch (1,3) .done .done)
def c2426 : Cut := ⟨2426,[(61310060517579817,66026219018932111),(28296951008113761,49519664264199081),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-19037877553598949,-8159090380113836),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f2426 : AnnotatedLeaf := [⟨⟨30214697674213504,[0, 5, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨41842896363714431,[0, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t2426 : CornerProof.Search := (.branch (1,0) .done .done)
def c2633 : Cut := ⟨2633,[(64847179393594037,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]⟩
def f2633 : AnnotatedLeaf := [⟨⟨28727592792239514,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨43330001245688421,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2633 : CornerProof.Search := (.branch (2,1) .done .done)
def c2746 : Cut := ⟨2746,[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f2746 : AnnotatedLeaf := [⟨⟨40428422005708564,[4, 0, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨31629172032219371,[4, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t2746 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c32476,c33642,c33705,c34119,c34898,c2426,c2633,c2746]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32476,t32476,c32476.box),(f33642,t33642,c33642.box),(f33705,t33705,c33705.box),(f34119,t34119,c34119.box),(f34898,t34898,c34898.box),(f2426,t2426,c2426.box),(f2633,t2633,c2633.box),(f2746,t2746,c2746.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32476 : FifthStrict.CornerKernel.rawCheck f32476 t32476 c32476.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32476 : StrictCut c32476 := physical c32476 f32476 t32476 check32476
theorem check33642 : FifthStrict.CornerKernel.rawCheck f33642 t33642 c33642.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33642 : StrictCut c33642 := physical c33642 f33642 t33642 check33642
theorem check33705 : FifthStrict.CornerKernel.rawCheck f33705 t33705 c33705.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33705 : StrictCut c33705 := physical c33705 f33705 t33705 check33705
theorem check34119 : FifthStrict.CornerKernel.rawCheck f34119 t34119 c34119.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34119 : StrictCut c34119 := physical c34119 f34119 t34119 check34119
theorem check34898 : FifthStrict.CornerKernel.rawCheck f34898 t34898 c34898.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34898 : StrictCut c34898 := physical c34898 f34898 t34898 check34898
theorem check2426 : FifthStrict.CornerKernel.rawCheck f2426 t2426 c2426.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2426 : StrictCut c2426 := physical c2426 f2426 t2426 check2426
theorem check2633 : FifthStrict.CornerKernel.rawCheck f2633 t2633 c2633.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2633 : StrictCut c2633 := physical c2633 f2633 t2633 check2633
theorem check2746 : FifthStrict.CornerKernel.rawCheck f2746 t2746 c2746.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2746 : StrictCut c2746 := physical c2746 f2746 t2746 check2746
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32476
  · exact area33642
  · exact area33705
  · exact area34119
  · exact area34898
  · exact area2426
  · exact area2633
  · exact area2746
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0003
