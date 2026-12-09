import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0615
def c18265 : Cut := ⟨18265,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f18265 : AnnotatedLeaf := [⟨⟨15397041858934001,[2, 10, 1, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6961275546308202,[0, 2, 10, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30588307261512599,[2, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7790339309771695,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6146697881247638,[0, 9, 2, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5173932180153799,[0, 7, 8, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t18265 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)
def c18319 : Cut := ⟨18319,[(60720540704910780,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,0)]⟩
def f18319 : AnnotatedLeaf := [⟨⟨9194783042305039,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16005859296603663,[0, 6, 2, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8016263870049753,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16389701885477985,[2, 7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15463571353869569,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6987414589621924,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t18319 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)
def c18329 : Cut := ⟨18329,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f18329 : AnnotatedLeaf := [⟨⟨1241100111813316,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28012139714450767,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16042230439251901,[2, 7, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5914207014592317,[4, 12, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7758341494411146,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13089575263408486,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t18329 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) (.branch (1,0) .done .done))
def c18340 : Cut := ⟨18340,[(61310060517579817,63668139768255964),(328952055469322472,339563412097365133),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f18340 : AnnotatedLeaf := [⟨⟨14321710545832356,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12204940610536285,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3598387343253696,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨7219246423668872,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9556052364867882,[2, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25157256749768843,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18340 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def c18352 : Cut := ⟨18352,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-6799241983428197,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f18352 : AnnotatedLeaf := [⟨⟨4032841532888437,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5906943110617079,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3158005054605895,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4873025153875516,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14359478683415686,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39727300502525321,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t18352 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done .done)))
def c18403 : Cut := ⟨18403,[(58951981266903670,60131020892241743),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-2719696793371279,-2039772595028460),(0,1076360310941548)]⟩
def f18403 : AnnotatedLeaf := [⟨⟨18631649624618397,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨149368402854002,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1786817059274893,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20049373275712216,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22606136680036664,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8834248995431760,[2, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t18403 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c18416 : Cut := ⟨18416,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-1022970677791026),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f18416 : AnnotatedLeaf := [⟨⟨11564584960012135,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7458966842339683,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13446931007370871,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨689536123630661,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨31714314092069802,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 9 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal)) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7183261012504780,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t18416 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done))
def c18417 : Cut := ⟨18417,[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f18417 : AnnotatedLeaf := [⟨⟨80128765146116,[2, 7, 10, 1, 5, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24042715713819982,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨133806556615195,[2, 7, 1, 11, 8, 5, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49657554182515,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20198510229574169,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27552775218589956,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t18417 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c18265,c18319,c18329,c18340,c18352,c18403,c18416,c18417]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18265,t18265,c18265.box),(f18319,t18319,c18319.box),(f18329,t18329,c18329.box),(f18340,t18340,c18340.box),(f18352,t18352,c18352.box),(f18403,t18403,c18403.box),(f18416,t18416,c18416.box),(f18417,t18417,c18417.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18265 : FifthStrict.CornerKernel.rawCheck f18265 t18265 c18265.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18265 : StrictCut c18265 := physical c18265 f18265 t18265 check18265
theorem check18319 : FifthStrict.CornerKernel.rawCheck f18319 t18319 c18319.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18319 : StrictCut c18319 := physical c18319 f18319 t18319 check18319
theorem check18329 : FifthStrict.CornerKernel.rawCheck f18329 t18329 c18329.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18329 : StrictCut c18329 := physical c18329 f18329 t18329 check18329
theorem check18340 : FifthStrict.CornerKernel.rawCheck f18340 t18340 c18340.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18340 : StrictCut c18340 := physical c18340 f18340 t18340 check18340
theorem check18352 : FifthStrict.CornerKernel.rawCheck f18352 t18352 c18352.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18352 : StrictCut c18352 := physical c18352 f18352 t18352 check18352
theorem check18403 : FifthStrict.CornerKernel.rawCheck f18403 t18403 c18403.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18403 : StrictCut c18403 := physical c18403 f18403 t18403 check18403
theorem check18416 : FifthStrict.CornerKernel.rawCheck f18416 t18416 c18416.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18416 : StrictCut c18416 := physical c18416 f18416 t18416 check18416
theorem check18417 : FifthStrict.CornerKernel.rawCheck f18417 t18417 c18417.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18417 : StrictCut c18417 := physical c18417 f18417 t18417 check18417
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18265
  · exact area18319
  · exact area18329
  · exact area18340
  · exact area18352
  · exact area18403
  · exact area18416
  · exact area18417
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0615
