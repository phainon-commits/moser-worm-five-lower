import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0176
def c29245 : Cut := ⟨29245,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(12916323731298582,14035125965128471),(-16049682635627305,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f29245 : AnnotatedLeaf := [⟨⟨16700046288194326,[9, 8, 1, 11, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨3096718695527627,[9, 8, 5, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25505337705677555,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1338446317140408,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25417045031388017,[9, 0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t29245 : CornerProof.Search := (.branch (1,3) .done .done)
def c29313 : Cut := ⟨29313,[(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(0,7074237752028440),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f29313 : AnnotatedLeaf := [⟨⟨142345093420659,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨508283171982344,[0, 9, 7, 2, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44442765241695884,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15996387485978953,[2, 10, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10967813044850093,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t29313 : CornerProof.Search := (.branch (2,0) .done .done)
def c29478 : Cut := ⟨29478,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f29478 : AnnotatedLeaf := [⟨⟨21337049708266442,[4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3227791753637504,[2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨278896395986905,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16265796418837367,[5, 12, 0, 9, 6, 2, 1]⟩,(.rotate 6 .terminal)⟩,⟨⟨30948059761199715,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t29478 : CornerProof.Search := (.branch (1,0) .done .done)
def c29490 : Cut := ⟨29490,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,0),(-8610882487532389,-2511089698343506),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f29490 : AnnotatedLeaf := [⟨⟨5594108225134501,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4730776247881441,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21911697232082342,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24169433364279481,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15651578968550169,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t29490 : CornerProof.Search := (.branch (1,3) .done .done)
def c29523 : Cut := ⟨29523,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]⟩
def f29523 : AnnotatedLeaf := [⟨⟨8834687610006669,[2, 1, 11, 8, 5, 12, 0, 9]⟩,.terminal⟩,⟨⟨9492789760470253,[9, 6, 2, 1, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨7310352298575538,[2, 7, 1, 5, 12, 0, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨17876787960419931,[9, 6, 2, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28542976408455542,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t29523 : CornerProof.Search := (.branch (2,0) .done .done)
def c29556 : Cut := ⟨29556,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]⟩
def f29556 : AnnotatedLeaf := [⟨⟨18867539939666804,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3817978029407503,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29750066386996801,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12121160747036701,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7500848934820126,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t29556 : CornerProof.Search := (.branch (1,3) .done .done)
def c29581 : Cut := ⟨29581,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(0,538180155470774)]⟩
def f29581 : AnnotatedLeaf := [⟨⟨11142122598787565,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨15020608910814656,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨10271798294990597,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨18619201045349200,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨17003863187985916,[12, 0, 6, 2, 1, 4]⟩,.terminal⟩]
def t29581 : CornerProof.Search := (.branch (2,1) .done .done)
def c29590 : Cut := ⟨29590,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f29590 : AnnotatedLeaf := [⟨⟨3416588991273948,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10445545007060476,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29474722850187621,[2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21037004624581039,[2, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7683732564824850,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29590 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c29245,c29313,c29478,c29490,c29523,c29556,c29581,c29590]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29245,t29245,c29245.box),(f29313,t29313,c29313.box),(f29478,t29478,c29478.box),(f29490,t29490,c29490.box),(f29523,t29523,c29523.box),(f29556,t29556,c29556.box),(f29581,t29581,c29581.box),(f29590,t29590,c29590.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29245 : FifthStrict.CornerKernel.rawCheck f29245 t29245 c29245.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29245 : StrictCut c29245 := physical c29245 f29245 t29245 check29245
theorem check29313 : FifthStrict.CornerKernel.rawCheck f29313 t29313 c29313.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29313 : StrictCut c29313 := physical c29313 f29313 t29313 check29313
theorem check29478 : FifthStrict.CornerKernel.rawCheck f29478 t29478 c29478.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29478 : StrictCut c29478 := physical c29478 f29478 t29478 check29478
theorem check29490 : FifthStrict.CornerKernel.rawCheck f29490 t29490 c29490.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29490 : StrictCut c29490 := physical c29490 f29490 t29490 check29490
theorem check29523 : FifthStrict.CornerKernel.rawCheck f29523 t29523 c29523.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29523 : StrictCut c29523 := physical c29523 f29523 t29523 check29523
theorem check29556 : FifthStrict.CornerKernel.rawCheck f29556 t29556 c29556.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29556 : StrictCut c29556 := physical c29556 f29556 t29556 check29556
theorem check29581 : FifthStrict.CornerKernel.rawCheck f29581 t29581 c29581.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29581 : StrictCut c29581 := physical c29581 f29581 t29581 check29581
theorem check29590 : FifthStrict.CornerKernel.rawCheck f29590 t29590 c29590.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29590 : StrictCut c29590 := physical c29590 f29590 t29590 check29590
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29245
  · exact area29313
  · exact area29478
  · exact area29490
  · exact area29523
  · exact area29556
  · exact area29581
  · exact area29590
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0176
