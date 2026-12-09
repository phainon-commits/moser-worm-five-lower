import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0281
def c20142 : Cut := ⟨20142,[(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-5439393586742557),(5640561816049822,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]⟩
def f20142 : AnnotatedLeaf := [⟨⟨27538156822429887,[9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3194062022986123,[9, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41325375192511924,[9, 0, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20142 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c20160 : Cut := ⟨20160,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20160 : AnnotatedLeaf := [⟨⟨45319304296812057,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨16824713669567264,[9, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9913576071548614,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t20160 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def c20163 : Cut := ⟨20163,[(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20163 : AnnotatedLeaf := [⟨⟨18145308062586479,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11551675181957309,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨42360610793384147,[4, 7, 0, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t20163 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c20166 : Cut := ⟨20166,[(0,2358079250676146),(123799160660497704,127336279536511924),(0,21222713256085320),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20166 : AnnotatedLeaf := [⟨⟨14614529981917967,[4, 7, 0, 2, 8, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨25307537545878554,[4, 7, 0, 8, 5, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨32135526510131414,[4, 7, 0, 2, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t20166 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c20169 : Cut := ⟨20169,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20169 : AnnotatedLeaf := [⟨⟨9600981139441658,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18266245277021689,[4, 7, 0, 9, 8, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨44190367621464588,[0, 9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t20169 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c20236 : Cut := ⟨20236,[(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8328954268555234)]⟩
def f20236 : AnnotatedLeaf := [⟨⟨20449440784805,[0, 8, 3, 4, 7]⟩,.terminal⟩,⟨⟨2427649958808941,[2, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨69609494638334188,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t20236 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done .done) .done)
def c20237 : Cut := ⟨20237,[(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]⟩
def f20237 : AnnotatedLeaf := [⟨⟨6807780267889734,[9, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨1072386406687950,[9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨64177427363350250,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t20237 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c20241 : Cut := ⟨20241,[(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]⟩
def f20241 : AnnotatedLeaf := [⟨⟨20449440784805,[0, 8, 3, 4, 7]⟩,.terminal⟩,⟨⟨2427649958808941,[2, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨69609494638334188,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t20241 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c20142,c20160,c20163,c20166,c20169,c20236,c20237,c20241]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20142,t20142,c20142.box),(f20160,t20160,c20160.box),(f20163,t20163,c20163.box),(f20166,t20166,c20166.box),(f20169,t20169,c20169.box),(f20236,t20236,c20236.box),(f20237,t20237,c20237.box),(f20241,t20241,c20241.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20142 : FifthStrict.CornerKernel.rawCheck f20142 t20142 c20142.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20142 : StrictCut c20142 := physical c20142 f20142 t20142 check20142
theorem check20160 : FifthStrict.CornerKernel.rawCheck f20160 t20160 c20160.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20160 : StrictCut c20160 := physical c20160 f20160 t20160 check20160
theorem check20163 : FifthStrict.CornerKernel.rawCheck f20163 t20163 c20163.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20163 : StrictCut c20163 := physical c20163 f20163 t20163 check20163
theorem check20166 : FifthStrict.CornerKernel.rawCheck f20166 t20166 c20166.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20166 : StrictCut c20166 := physical c20166 f20166 t20166 check20166
theorem check20169 : FifthStrict.CornerKernel.rawCheck f20169 t20169 c20169.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20169 : StrictCut c20169 := physical c20169 f20169 t20169 check20169
theorem check20236 : FifthStrict.CornerKernel.rawCheck f20236 t20236 c20236.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20236 : StrictCut c20236 := physical c20236 f20236 t20236 check20236
theorem check20237 : FifthStrict.CornerKernel.rawCheck f20237 t20237 c20237.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20237 : StrictCut c20237 := physical c20237 f20237 t20237 check20237
theorem check20241 : FifthStrict.CornerKernel.rawCheck f20241 t20241 c20241.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20241 : StrictCut c20241 := physical c20241 f20241 t20241 check20241
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20142
  · exact area20160
  · exact area20163
  · exact area20166
  · exact area20169
  · exact area20236
  · exact area20237
  · exact area20241
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0281
