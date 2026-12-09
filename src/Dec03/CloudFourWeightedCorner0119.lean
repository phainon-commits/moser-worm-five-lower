import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0119
def c26372 : Cut := ⟨26372,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26372 : AnnotatedLeaf := [⟨⟨1662465395746196,[4, 0, 2, 3, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨25732046846754497,[4, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29039906257470582,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15623175537956659,[9, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t26372 : CornerProof.Search := (.branch (0,0) .done .done)
def c26452 : Cut := ⟨26452,[(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f26452 : AnnotatedLeaf := [⟨⟨11691468704139272,[2, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5599511247645250,[0, 9, 2, 10, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨30741962946943015,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24024651139200398,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26452 : CornerProof.Search := (.branch (2,3) .done .done)
def c26552 : Cut := ⟨26552,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26552 : AnnotatedLeaf := [⟨⟨5067853390898330,[9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23997827363556460,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨21766455733665777,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21225457549807367,[9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26552 : CornerProof.Search := (.branch (1,3) .done .done)
def c26641 : Cut := ⟨26641,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(4421398595017775,5305678314021330),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f26641 : AnnotatedLeaf := [⟨⟨17829445256445884,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15424395081143028,[2, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19817465276788370,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18986288423550651,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26641 : CornerProof.Search := (.branch (2,1) .done .done)
def c26645 : Cut := ⟨26645,[(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f26645 : AnnotatedLeaf := [⟨⟨3721353987767390,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24845414541202783,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33379790815014124,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10111034693943638,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26645 : CornerProof.Search := (.branch (2,0) .done .done)
def c26667 : Cut := ⟨26667,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f26667 : AnnotatedLeaf := [⟨⟨8161248785124398,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5066307246036751,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40708764196332179,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18121273810434606,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26667 : CornerProof.Search := (.branch (2,3) .done .done)
def c26775 : Cut := ⟨26775,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-6458161865649292,-5381801554707744),(-1359848396685640,-679924198342820),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f26775 : AnnotatedLeaf := [⟨⟨1218351457317948,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11369860397429532,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15153231690254388,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44316150492926066,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26775 : CornerProof.Search := (.branch (0,1) .done .done)
def c26983 : Cut := ⟨26983,[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-19037877553598949,-13598483966856393),(-6458161865649292,-2152720621883098),(-8159090380113836,0),(0,4305441243766194)]⟩
def f26983 : AnnotatedLeaf := [⟨⟨18701938709125852,[4, 0, 6, 2, 7, 12, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19438731211043367,[4, 0, 6, 2, 7, 1, 9, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14796880514657416,[2, 1, 5, 11, 6]⟩,.terminal⟩,⟨⟨19120043603101298,[4, 0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t26983 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c26372,c26452,c26552,c26641,c26645,c26667,c26775,c26983]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26372,t26372,c26372.box),(f26452,t26452,c26452.box),(f26552,t26552,c26552.box),(f26641,t26641,c26641.box),(f26645,t26645,c26645.box),(f26667,t26667,c26667.box),(f26775,t26775,c26775.box),(f26983,t26983,c26983.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26372 : FifthStrict.CornerKernel.rawCheck f26372 t26372 c26372.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26372 : StrictCut c26372 := physical c26372 f26372 t26372 check26372
theorem check26452 : FifthStrict.CornerKernel.rawCheck f26452 t26452 c26452.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26452 : StrictCut c26452 := physical c26452 f26452 t26452 check26452
theorem check26552 : FifthStrict.CornerKernel.rawCheck f26552 t26552 c26552.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26552 : StrictCut c26552 := physical c26552 f26552 t26552 check26552
theorem check26641 : FifthStrict.CornerKernel.rawCheck f26641 t26641 c26641.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26641 : StrictCut c26641 := physical c26641 f26641 t26641 check26641
theorem check26645 : FifthStrict.CornerKernel.rawCheck f26645 t26645 c26645.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26645 : StrictCut c26645 := physical c26645 f26645 t26645 check26645
theorem check26667 : FifthStrict.CornerKernel.rawCheck f26667 t26667 c26667.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26667 : StrictCut c26667 := physical c26667 f26667 t26667 check26667
theorem check26775 : FifthStrict.CornerKernel.rawCheck f26775 t26775 c26775.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26775 : StrictCut c26775 := physical c26775 f26775 t26775 check26775
theorem check26983 : FifthStrict.CornerKernel.rawCheck f26983 t26983 c26983.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26983 : StrictCut c26983 := physical c26983 f26983 t26983 check26983
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26372
  · exact area26452
  · exact area26552
  · exact area26641
  · exact area26645
  · exact area26667
  · exact area26775
  · exact area26983
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0119
