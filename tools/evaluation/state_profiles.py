"""Declared machine-state layouts for retained stage observations.

Legacy stages keep their scalar replay contract. Stage v10 explicitly opts into
the ordinary SSE layout, including original XMM words and instruction scratch.
Those source slots remain observable; fresh transformation captures follow them.
"""
from dataclasses import dataclass
import json

from .semantics import ProtocolError


@dataclass(frozen=True)
class Profile:
    registers: int
    fault_sizes: tuple

    def initial(self, pointer):
        words = [0] * self.registers
        words[4], words[7] = 4600, pointer
        return words


SCALAR = Profile(32, (1, 2, 4, 8))
SSE128 = Profile(80, (1, 2, 4, 8, 16))
SSE_SCHEMA = 'nirvana-evaluation-stages-v10'
SSE_CONTRACT = 'nirvana-stage-input-state-v10'


def sse_descriptor():
    return {
        'model': 'x86-64-sse128-state4-v1',
        'registers': 80,
        'scalar_slots': {'start': 0, 'count': 32},
        'xmm': {'start': 32, 'count': 16, 'words': 2, 'order': 'low-high'},
        'scratch_slots': {'start': 64, 'count': 16},
        'fault_access_bytes': [1, 2, 4, 8, 16],
    }


def for_stages(value, original_registers):
    if value.get('schema') != SSE_SCHEMA:
        if 'machine_state' in value:
            raise ProtocolError('machine-state declaration requires stage v10')
        return SCALAR
    if (value.get('contract') != SSE_CONTRACT
            or type(original_registers) is not int or original_registers != 80
            or type(value.get('original_registers')) is not int or value['original_registers'] != 80):
        raise ProtocolError('SSE machine-state register boundary')
    declared = value.get('machine_state')
    try:
        exact = (isinstance(declared, dict)
                 and json.dumps(declared, sort_keys=True, allow_nan=False)
                 == json.dumps(sse_descriptor(), sort_keys=True))
    except (TypeError, ValueError):
        exact = False
    if not exact:
        raise ProtocolError('SSE machine-state layout or fault sizes')
    return SSE128
