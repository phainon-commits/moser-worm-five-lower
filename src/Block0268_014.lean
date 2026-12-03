import CropIntegerSnapshot
set_option maxHeartbeats 0
set_option maxRecDepth 65536
open WormCoverage WormCoverage.Historical.Later
namespace FifthStrict.CropIntegerSnapshot.Block0268_014
def sourceRows : List Entry := [((268,3161,5,0),[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)])]
def targetRows : List Entry := []
def source : Ledger := ledger sourceRows
def target : Ledger := ledger targetRows
end FifthStrict.CropIntegerSnapshot.Block0268_014
