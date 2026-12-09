import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0086
def c1299 : Cut := ⟨1299,[(0,9432317002704587),(261746796825052290,262631076544055845),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f1299 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t1299 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done))
def c1301 : Cut := ⟨1301,[(4716158501352293,9432317002704587),(258209677949038070,259093957668041625),(0,7074237752028440),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,3399620991714097),(0,2152720621883097)]⟩
def f1301 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 5, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t1301 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c1302 : Cut := ⟨1302,[(9432317002704587,14148475504056880),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,7803612254326226),(5439393586742556,8159090380113834),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f1302 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 10, 3, 4, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t1302 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c1303 : Cut := ⟨1303,[(16506554754733027,17685594380071100),(254672559073023850,268821034577080730),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f1303 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 8, 12, 1, 5, 10, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t1303 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c1305 : Cut := ⟨1305,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-7486857519286632,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f1305 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 2, 7, 1, 5, 10]⟩,.terminal⟩]
def t1305 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done (.branch (2,0) .done .done)))
def c1314 : Cut := ⟨1314,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(218417090593878093,219301370312881648),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-6119317785085377,-5439393586742557),(4305441243766194,4843621399236968)]⟩
def f1314 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 0, 6, 2, 1, 10, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t1314 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done))
def c1320 : Cut := ⟨1320,[(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,538180155470774),(-20747256982692261,-16318180760227671),(-4251700690132708,0),(-2719696793371279,0),(4305441243766194,6618118195198446)]⟩
def f1320 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 4, 11]⟩,(.rotate 2 .terminal)⟩]
def t1320 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)
def c1321 : Cut := ⟨1321,[(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15595177920081194),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)]⟩
def f1321 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 12, 1, 9, 5, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t1321 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done)
def cuts : List Cut := [c1299,c1301,c1302,c1303,c1305,c1314,c1320,c1321]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1299,t1299,c1299.box),(f1301,t1301,c1301.box),(f1302,t1302,c1302.box),(f1303,t1303,c1303.box),(f1305,t1305,c1305.box),(f1314,t1314,c1314.box),(f1320,t1320,c1320.box),(f1321,t1321,c1321.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1299 : FifthStrict.CornerKernel.rawCheck f1299 t1299 c1299.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1299 : StrictCut c1299 := physical c1299 f1299 t1299 check1299
theorem check1301 : FifthStrict.CornerKernel.rawCheck f1301 t1301 c1301.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1301 : StrictCut c1301 := physical c1301 f1301 t1301 check1301
theorem check1302 : FifthStrict.CornerKernel.rawCheck f1302 t1302 c1302.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1302 : StrictCut c1302 := physical c1302 f1302 t1302 check1302
theorem check1303 : FifthStrict.CornerKernel.rawCheck f1303 t1303 c1303.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1303 : StrictCut c1303 := physical c1303 f1303 t1303 check1303
theorem check1305 : FifthStrict.CornerKernel.rawCheck f1305 t1305 c1305.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1305 : StrictCut c1305 := physical c1305 f1305 t1305 check1305
theorem check1314 : FifthStrict.CornerKernel.rawCheck f1314 t1314 c1314.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1314 : StrictCut c1314 := physical c1314 f1314 t1314 check1314
theorem check1320 : FifthStrict.CornerKernel.rawCheck f1320 t1320 c1320.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1320 : StrictCut c1320 := physical c1320 f1320 t1320 check1320
theorem check1321 : FifthStrict.CornerKernel.rawCheck f1321 t1321 c1321.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1321 : StrictCut c1321 := physical c1321 f1321 t1321 check1321
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1299
  · exact area1301
  · exact area1302
  · exact area1303
  · exact area1305
  · exact area1314
  · exact area1320
  · exact area1321
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0086
