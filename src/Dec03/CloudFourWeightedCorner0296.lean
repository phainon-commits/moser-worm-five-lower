import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0296
def c31822 : Cut := ⟨31822,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f31822 : AnnotatedLeaf := [⟨⟨19613028298842762,[4, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨97379425216390,[4, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨52347186313868783,[4, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31822 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c31901 : Cut := ⟨31901,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31901 : AnnotatedLeaf := [⟨⟨64536892796103946,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3760575080317422,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3760126161506566,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t31901 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c31945 : Cut := ⟨31945,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31945 : AnnotatedLeaf := [⟨⟨61707079399314272,[0, 6, 2, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5175257319306831,[0, 6, 2, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5175257319306831,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩]
def t31945 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done .done) .done)
def c32034 : Cut := ⟨32034,[(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,7479166181771014),(-4305441243766195,-2152720621883098)]⟩
def f32034 : AnnotatedLeaf := [⟨⟨20760383189434607,[2, 7, 10, 11, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5573113308383823,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨45724097540109504,[0, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32034 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def c32135 : Cut := ⟨32135,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]⟩
def f32135 : AnnotatedLeaf := [⟨⟨35093127647171998,[2, 7, 12, 9, 1, 10, 0, 11, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19702050916648197,[0, 11, 2, 12, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨17262415474107739,[0, 11, 2, 7, 12, 9, 1, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t32135 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c32265 : Cut := ⟨32265,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f32265 : AnnotatedLeaf := [⟨⟨8448499546446413,[0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33892550492460198,[0, 9, 8, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29716543999021324,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32265 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c32372 : Cut := ⟨32372,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]⟩
def f32372 : AnnotatedLeaf := [⟨⟨25959919260124249,[2, 3, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8847311091675797,[2, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37250363686127888,[2, 5, 1, 11, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t32372 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done .done) .done)
def c32388 : Cut := ⟨32388,[(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32388 : AnnotatedLeaf := [⟨⟨39123939025373170,[9, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8525380243483675,[9, 7, 2, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24408274769071090,[0, 7, 8, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩]
def t32388 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c31822,c31901,c31945,c32034,c32135,c32265,c32372,c32388]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31822,t31822,c31822.box),(f31901,t31901,c31901.box),(f31945,t31945,c31945.box),(f32034,t32034,c32034.box),(f32135,t32135,c32135.box),(f32265,t32265,c32265.box),(f32372,t32372,c32372.box),(f32388,t32388,c32388.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31822 : FifthStrict.CornerKernel.rawCheck f31822 t31822 c31822.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31822 : StrictCut c31822 := physical c31822 f31822 t31822 check31822
theorem check31901 : FifthStrict.CornerKernel.rawCheck f31901 t31901 c31901.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31901 : StrictCut c31901 := physical c31901 f31901 t31901 check31901
theorem check31945 : FifthStrict.CornerKernel.rawCheck f31945 t31945 c31945.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31945 : StrictCut c31945 := physical c31945 f31945 t31945 check31945
theorem check32034 : FifthStrict.CornerKernel.rawCheck f32034 t32034 c32034.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32034 : StrictCut c32034 := physical c32034 f32034 t32034 check32034
theorem check32135 : FifthStrict.CornerKernel.rawCheck f32135 t32135 c32135.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32135 : StrictCut c32135 := physical c32135 f32135 t32135 check32135
theorem check32265 : FifthStrict.CornerKernel.rawCheck f32265 t32265 c32265.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32265 : StrictCut c32265 := physical c32265 f32265 t32265 check32265
theorem check32372 : FifthStrict.CornerKernel.rawCheck f32372 t32372 c32372.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32372 : StrictCut c32372 := physical c32372 f32372 t32372 check32372
theorem check32388 : FifthStrict.CornerKernel.rawCheck f32388 t32388 c32388.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32388 : StrictCut c32388 := physical c32388 f32388 t32388 check32388
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31822
  · exact area31901
  · exact area31945
  · exact area32034
  · exact area32135
  · exact area32265
  · exact area32372
  · exact area32388
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0296
