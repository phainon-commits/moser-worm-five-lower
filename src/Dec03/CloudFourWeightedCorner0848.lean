import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0848
def c27645 : Cut := ⟨27645,[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f27645 : AnnotatedLeaf := [⟨⟨23390110500307691,[2, 10, 3, 7, 0]⟩,.terminal⟩,⟨⟨8591233399035795,[0, 8, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨34557160703201666,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨5519089435382782,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t27645 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,3) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done) .done)
def c27772 : Cut := ⟨27772,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f27772 : AnnotatedLeaf := [⟨⟨10727160546964395,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16442897018739301,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17062761878364388,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27824774593859850,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27772 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)))
def c27890 : Cut := ⟨27890,[(66026219018932111,73100456770960552),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2959990855089260,-2690900777353873)]⟩
def f27890 : AnnotatedLeaf := [⟨⟨7708738127539347,[0, 9, 2, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨41143671376678966,[8, 1, 11, 6, 0, 9, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15669155921057825,[0, 9, 7, 8, 10, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨7536028612651796,[8, 10, 3, 6, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩]
def t27890 : CornerProof.Search := (.branch (2,3) (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done) .done)
def c28171 : Cut := ⟨28171,[(64847179393594037,66026219018932111),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28171 : AnnotatedLeaf := [⟨⟨19911333623677668,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1263665884135015,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19075500192540437,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31807094337574814,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t28171 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) (.branch (2,3) (.branch (1,0) .done .done) .done) .done)) .done)
def c28175 : Cut := ⟨28175,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,10611356628042660),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28175 : AnnotatedLeaf := [⟨⟨14174015176196725,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16303989665600246,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29317979323109113,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12261609873021850,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t28175 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done) .done)
def c28209 : Cut := ⟨28209,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-5381801554707744,-4305441243766195),(679924198342819,1359848396685639),(-1614540466412324,-1076360310941549)]⟩
def f28209 : AnnotatedLeaf := [⟨⟨9615269862493733,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17981087778986636,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨16304805485375138,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨28156430911072427,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28209 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done))) .done)
def c28267 : Cut := ⟨28267,[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f28267 : AnnotatedLeaf := [⟨⟨24957419135993081,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨14495123486952905,[2, 7, 10, 3, 4, 12, 0, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24271923066176880,[2, 7, 10, 3, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8333128348805068,[2, 7, 10, 3, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t28267 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done) .done))
def c28331 : Cut := ⟨28331,[(68384298269608258,70742377520284405),(311266461089251372,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(0,1076360310941548)]⟩
def f28331 : AnnotatedLeaf := [⟨⟨618432571448259,[0, 9, 6, 7, 3, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27758596639089815,[0, 2, 1, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26225154472751389,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17455410354638471,[0, 6, 7, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t28331 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done .done)))) .done)
def cuts : List Cut := [c27645,c27772,c27890,c28171,c28175,c28209,c28267,c28331]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27645,t27645,c27645.box),(f27772,t27772,c27772.box),(f27890,t27890,c27890.box),(f28171,t28171,c28171.box),(f28175,t28175,c28175.box),(f28209,t28209,c28209.box),(f28267,t28267,c28267.box),(f28331,t28331,c28331.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27645 : FifthStrict.CornerKernel.rawCheck f27645 t27645 c27645.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27645 : StrictCut c27645 := physical c27645 f27645 t27645 check27645
theorem check27772 : FifthStrict.CornerKernel.rawCheck f27772 t27772 c27772.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27772 : StrictCut c27772 := physical c27772 f27772 t27772 check27772
theorem check27890 : FifthStrict.CornerKernel.rawCheck f27890 t27890 c27890.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27890 : StrictCut c27890 := physical c27890 f27890 t27890 check27890
theorem check28171 : FifthStrict.CornerKernel.rawCheck f28171 t28171 c28171.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28171 : StrictCut c28171 := physical c28171 f28171 t28171 check28171
theorem check28175 : FifthStrict.CornerKernel.rawCheck f28175 t28175 c28175.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28175 : StrictCut c28175 := physical c28175 f28175 t28175 check28175
theorem check28209 : FifthStrict.CornerKernel.rawCheck f28209 t28209 c28209.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28209 : StrictCut c28209 := physical c28209 f28209 t28209 check28209
theorem check28267 : FifthStrict.CornerKernel.rawCheck f28267 t28267 c28267.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28267 : StrictCut c28267 := physical c28267 f28267 t28267 check28267
theorem check28331 : FifthStrict.CornerKernel.rawCheck f28331 t28331 c28331.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28331 : StrictCut c28331 := physical c28331 f28331 t28331 check28331
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27645
  · exact area27772
  · exact area27890
  · exact area28171
  · exact area28175
  · exact area28209
  · exact area28267
  · exact area28331
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0848
