import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0777
def c27958 : Cut := ⟨27958,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27958 : AnnotatedLeaf := [⟨⟨18134086587390459,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11173028150612876,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9470545283489823,[2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5985342265441217,[2, 10, 1, 5, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11010158820930014,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 4 6 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16284432930063543,[2, 7, 10, 1, 11, 5, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t27958 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done)))
def c27965 : Cut := ⟨27965,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f27965 : AnnotatedLeaf := [⟨⟨4758067773365639,[4, 0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18541816844741376,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨591601709543853,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9710093981215526,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16216440897606821,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22239572831454718,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27965 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))))
def c27983 : Cut := ⟨27983,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f27983 : AnnotatedLeaf := [⟨⟨6421789288270961,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨363061971750379,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23752487564626056,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6265513660468989,[2, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23787754929084088,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11466986623727460,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27983 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) (.branch (2,3) .done .done) .done)))
def c27998 : Cut := ⟨27998,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f27998 : AnnotatedLeaf := [⟨⟨21866134012304759,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨749849482072375,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4082582093386442,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17002481826904345,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17144460291144194,[0, 9, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11212086332115817,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27998 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))
def c28021 : Cut := ⟨28021,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f28021 : AnnotatedLeaf := [⟨⟨12298268970114132,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6034226077198522,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14779294225093408,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨21547866737856580,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨8074862842978516,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9323075184686776,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t28021 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)
def c28022 : Cut := ⟨28022,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f28022 : AnnotatedLeaf := [⟨⟨12298268970114132,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6034226077198522,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14779294225093408,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21547866737856580,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8074862842978516,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9323075184686776,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t28022 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))
def c28028 : Cut := ⟨28028,[(60131020892241743,61310060517579817),(330720614907329582,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f28028 : AnnotatedLeaf := [⟨⟨6816201927135323,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4764930615437473,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19925642532471344,[2, 7, 10, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16779777528294182,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15352983915781214,[2, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8418057518808397,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28028 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done))
def c28045 : Cut := ⟨28045,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f28045 : AnnotatedLeaf := [⟨⟨16725373845348138,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14808332354655820,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16972514243437990,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13482535385196556,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨2093652636243256,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7975185573046173,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28045 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def cuts : List Cut := [c27958,c27965,c27983,c27998,c28021,c28022,c28028,c28045]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27958,t27958,c27958.box),(f27965,t27965,c27965.box),(f27983,t27983,c27983.box),(f27998,t27998,c27998.box),(f28021,t28021,c28021.box),(f28022,t28022,c28022.box),(f28028,t28028,c28028.box),(f28045,t28045,c28045.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27958 : FifthStrict.CornerKernel.rawCheck f27958 t27958 c27958.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27958 : StrictCut c27958 := physical c27958 f27958 t27958 check27958
theorem check27965 : FifthStrict.CornerKernel.rawCheck f27965 t27965 c27965.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27965 : StrictCut c27965 := physical c27965 f27965 t27965 check27965
theorem check27983 : FifthStrict.CornerKernel.rawCheck f27983 t27983 c27983.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27983 : StrictCut c27983 := physical c27983 f27983 t27983 check27983
theorem check27998 : FifthStrict.CornerKernel.rawCheck f27998 t27998 c27998.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27998 : StrictCut c27998 := physical c27998 f27998 t27998 check27998
theorem check28021 : FifthStrict.CornerKernel.rawCheck f28021 t28021 c28021.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28021 : StrictCut c28021 := physical c28021 f28021 t28021 check28021
theorem check28022 : FifthStrict.CornerKernel.rawCheck f28022 t28022 c28022.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28022 : StrictCut c28022 := physical c28022 f28022 t28022 check28022
theorem check28028 : FifthStrict.CornerKernel.rawCheck f28028 t28028 c28028.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28028 : StrictCut c28028 := physical c28028 f28028 t28028 check28028
theorem check28045 : FifthStrict.CornerKernel.rawCheck f28045 t28045 c28045.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28045 : StrictCut c28045 := physical c28045 f28045 t28045 check28045
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27958
  · exact area27965
  · exact area27983
  · exact area27998
  · exact area28021
  · exact area28022
  · exact area28028
  · exact area28045
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0777
