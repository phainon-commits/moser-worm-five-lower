import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0551
def c29208 : Cut := ⟨29208,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29208 : AnnotatedLeaf := [⟨⟨32619295327825802,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15847446656891584,[4, 12, 0, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨18707020210657407,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4883831842553141,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t29208 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (0,1) .done .done) .done) .done)
def c29285 : Cut := ⟨29285,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]⟩
def f29285 : AnnotatedLeaf := [⟨⟨24151979525963453,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23601683678688736,[0, 9, 8, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨336074600980262,[0, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23967856232295483,[0, 8, 2, 5, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 1 6 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t29285 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done))
def c29306 : Cut := ⟨29306,[(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,4305441243766194)]⟩
def f29306 : AnnotatedLeaf := [⟨⟨4760074077714504,[0, 8, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11285079233724357,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32612962330000997,[0, 8, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23399478396488076,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t29306 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def c29314 : Cut := ⟨29314,[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f29314 : AnnotatedLeaf := [⟨⟨7408702699871589,[0, 7, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6118716338362340,[0, 2, 10, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7656422512827960,[0, 9, 7, 8, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨50873752486866045,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t29314 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c29487 : Cut := ⟨29487,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-1245205665291221),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f29487 : AnnotatedLeaf := [⟨⟨18336750894599228,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨31128183539220145,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10692337572451222,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11900322031657340,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t29487 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c29513 : Cut := ⟨29513,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3365829673062004),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f29513 : AnnotatedLeaf := [⟨⟨18748973871288546,[0, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨25549916089676863,[12, 0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨3159991102854763,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨24598712974107762,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t29513 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c29565 : Cut := ⟨29565,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f29565 : AnnotatedLeaf := [⟨⟨23682246350983902,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4545107607237402,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨33909895153780796,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9920344925925834,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t29565 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)
def c29716 : Cut := ⟨29716,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f29716 : AnnotatedLeaf := [⟨⟨36793140634639837,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4222817993052490,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19062802942957816,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11978832467277790,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29716 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c29208,c29285,c29306,c29314,c29487,c29513,c29565,c29716]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29208,t29208,c29208.box),(f29285,t29285,c29285.box),(f29306,t29306,c29306.box),(f29314,t29314,c29314.box),(f29487,t29487,c29487.box),(f29513,t29513,c29513.box),(f29565,t29565,c29565.box),(f29716,t29716,c29716.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29208 : FifthStrict.CornerKernel.rawCheck f29208 t29208 c29208.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29208 : StrictCut c29208 := physical c29208 f29208 t29208 check29208
theorem check29285 : FifthStrict.CornerKernel.rawCheck f29285 t29285 c29285.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29285 : StrictCut c29285 := physical c29285 f29285 t29285 check29285
theorem check29306 : FifthStrict.CornerKernel.rawCheck f29306 t29306 c29306.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29306 : StrictCut c29306 := physical c29306 f29306 t29306 check29306
theorem check29314 : FifthStrict.CornerKernel.rawCheck f29314 t29314 c29314.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29314 : StrictCut c29314 := physical c29314 f29314 t29314 check29314
theorem check29487 : FifthStrict.CornerKernel.rawCheck f29487 t29487 c29487.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29487 : StrictCut c29487 := physical c29487 f29487 t29487 check29487
theorem check29513 : FifthStrict.CornerKernel.rawCheck f29513 t29513 c29513.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29513 : StrictCut c29513 := physical c29513 f29513 t29513 check29513
theorem check29565 : FifthStrict.CornerKernel.rawCheck f29565 t29565 c29565.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29565 : StrictCut c29565 := physical c29565 f29565 t29565 check29565
theorem check29716 : FifthStrict.CornerKernel.rawCheck f29716 t29716 c29716.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29716 : StrictCut c29716 := physical c29716 f29716 t29716 check29716
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29208
  · exact area29285
  · exact area29306
  · exact area29314
  · exact area29487
  · exact area29513
  · exact area29565
  · exact area29716
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0551
