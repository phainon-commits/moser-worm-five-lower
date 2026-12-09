import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0751
def c26668 : Cut := ⟨26668,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f26668 : AnnotatedLeaf := [⟨⟨30065455330156929,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1829209408367744,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28675720504522369,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7888540711642156,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3598668083238736,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t26668 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (2,3) (.branch (0,3) .done .done) .done)) .done)
def c26821 : Cut := ⟨26821,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,10611356628042660),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,0),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26821 : AnnotatedLeaf := [⟨⟨18779880328900016,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16941568605244298,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11660449662640119,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11859667004845620,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12816028436297881,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26821 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done)
def c26872 : Cut := ⟨26872,[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12890752652902344,-10841121227929607),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f26872 : AnnotatedLeaf := [⟨⟨5122631645943557,[0, 6, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1747705638382987,[0, 6, 7, 10, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24066196113182805,[0, 9, 2, 10, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12761019007674952,[0, 9, 6, 7, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28360041632743633,[0, 9, 6, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t26872 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))
def c26929 : Cut := ⟨26929,[(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26929 : AnnotatedLeaf := [⟨⟨4873748535189038,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9757563516265174,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12736906158809259,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20405693034198187,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24283682793466276,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t26929 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) .done (.branch (2,1) .done .done)) .done) .done)
def c26995 : Cut := ⟨26995,[(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-8159090380113836,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26995 : AnnotatedLeaf := [⟨⟨5411177701003571,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18243639494491658,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11803604875984147,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31293140922732766,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5306031043715791,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t26995 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done) .done)
def c27087 : Cut := ⟨27087,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-125952350922655)]⟩
def f27087 : AnnotatedLeaf := [⟨⟨8096213572074685,[2, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18408417720304688,[6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1069481044496341,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34002293631719210,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10481188069333010,[0, 9, 6, 2, 1, 4]⟩,(.rotate 4 .terminal)⟩]
def t27087 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))))
def c27100 : Cut := ⟨27100,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f27100 : AnnotatedLeaf := [⟨⟨6452936117720344,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨32587618226143619,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15710543960996854,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6278479494058837,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11028016239008279,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t27100 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done))
def c27226 : Cut := ⟨27226,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f27226 : AnnotatedLeaf := [⟨⟨15598356756440533,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨250101100516643,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨9602860483154622,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17194998118090475,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29411277579725661,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27226 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def cuts : List Cut := [c26668,c26821,c26872,c26929,c26995,c27087,c27100,c27226]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26668,t26668,c26668.box),(f26821,t26821,c26821.box),(f26872,t26872,c26872.box),(f26929,t26929,c26929.box),(f26995,t26995,c26995.box),(f27087,t27087,c27087.box),(f27100,t27100,c27100.box),(f27226,t27226,c27226.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26668 : FifthStrict.CornerKernel.rawCheck f26668 t26668 c26668.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26668 : StrictCut c26668 := physical c26668 f26668 t26668 check26668
theorem check26821 : FifthStrict.CornerKernel.rawCheck f26821 t26821 c26821.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26821 : StrictCut c26821 := physical c26821 f26821 t26821 check26821
theorem check26872 : FifthStrict.CornerKernel.rawCheck f26872 t26872 c26872.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26872 : StrictCut c26872 := physical c26872 f26872 t26872 check26872
theorem check26929 : FifthStrict.CornerKernel.rawCheck f26929 t26929 c26929.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26929 : StrictCut c26929 := physical c26929 f26929 t26929 check26929
theorem check26995 : FifthStrict.CornerKernel.rawCheck f26995 t26995 c26995.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26995 : StrictCut c26995 := physical c26995 f26995 t26995 check26995
theorem check27087 : FifthStrict.CornerKernel.rawCheck f27087 t27087 c27087.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27087 : StrictCut c27087 := physical c27087 f27087 t27087 check27087
theorem check27100 : FifthStrict.CornerKernel.rawCheck f27100 t27100 c27100.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27100 : StrictCut c27100 := physical c27100 f27100 t27100 check27100
theorem check27226 : FifthStrict.CornerKernel.rawCheck f27226 t27226 c27226.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27226 : StrictCut c27226 := physical c27226 f27226 t27226 check27226
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26668
  · exact area26821
  · exact area26872
  · exact area26929
  · exact area26995
  · exact area27087
  · exact area27100
  · exact area27226
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0751
